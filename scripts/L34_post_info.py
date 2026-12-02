"""L34 sonrası bilgi ölçümleri (salt okuma; Lean derlemesi yok; faz5_L34 kaydına dokunulmaz).

Ölçümler:
 1. Tüm paketlerin .olean liste sha'sı: m8c_util.provenance (değiştirilmeden çağrılır; #364'teki tanım,
    all_packages_list_sha256 ve n_olean_all). TSV büyük dosya yoluna yazılır (results_big/L34_post_info/<ts>/).
    Beklenen (#364): 9f57f8e7aee2b43b9672f171322df5fdfbf965331cf2cf010535397182c0cb54, 9049 dosya;
    Mathlib 4ff47481…b585, 8643 dosya.
 2. Statement.lean tam sha256 ve yorumsuz sha256 (statement_hash.lean_rule, R1–R5; değiştirilmeden içe aktarılır).
    Beklenen (#408): b63ddde7…4843 ve ee398ed1…432b. Ek: code/lean kaynak ağacı = L34 kaynak donması
    (results/L34_prep2/20261201-160840/source_freeze_sha256.txt; dosya sha 73be1a13…d1ba), faz5_L34_util.src_tree ve
    sha_list ile (L34 verify ile aynı yöntem).
 3. Goldbach .olean liste sha'sı bağımsız yeniden hesap: faz5_L34_util.cmd_olean biçimi ("<sha256> *<relpath>",
    relpath BUILD_DIR'e göre, relpath'e göre sıralı, '\\n' ile birleştirilip sonda '\\n'), burada ayrı kodla yazıldı.
    Beklenen: 985f84d027261c45117d793378edc9c752288da5bceff342dc98b265346424b4 (137 dosya); ayrıca faz5_L34
    olean_check_end.txt ile bayt eşitliği (yalnız okunur).
Kullanım: python -B code/scripts/L34_post_info.py [--smoke]
  --smoke: ölçüm 1 atlanır; kayıt results/L34_post_info_smoke/<ts>/ altına gider.
"""
import datetime
import hashlib
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from runrec import RunRec, ROOT, sha256_file, sha256_bytes  # noqa: E402
import m8c_util  # noqa: E402 (değiştirilmeden)
from statement_hash import lean_rule  # noqa: E402 (değiştirilmeden)
from faz5_L34_util import src_tree, sha_list, SRC_FREEZE, BUILD_DIR, PKG_DIR  # noqa: E402 (değiştirilmeden)

L34_RUN = os.path.join(ROOT, 'results', 'faz5_L34', '20261201-1751')
LTAR_DIR = '<user-home>/.cache/mathlib'
BIG_ROOT = '<data>/results_big'
EXP = {
    'all_packages_list_sha256': '9f57f8e7aee2b43b9672f171322df5fdfbf965331cf2cf010535397182c0cb54',
    'n_olean_all': 9049,
    'mathlib_list_sha256': '4ff47481f84e7410951164f24507ff6dbfe7a3a183b6890b0210c454f80eb585',
    'mathlib_n_olean': 8643,
    'statement_full': 'b63ddde78dfa4bb8c087c2f17edfb4807207888b3cc7927d3ccb4dc640d44843',
    'statement_stripped': 'ee398ed1e8ce3e4a5fd142131796f35c449bdc922d950ae3b71ec4fa5393432b',
    'src_freeze_file_sha256': '73be1a1397bbce40109168b08db01ea9ad159c9ba269120eb16ab5855398d1ba',
    'src_freeze_n': 140,
    'goldbach_olean_list_sha256': '985f84d027261c45117d793378edc9c752288da5bceff342dc98b265346424b4',
    'goldbach_olean_n': 137,
}
STATEMENT = os.path.join(ROOT, 'code', 'lean', 'Goldbach', 'Statement.lean')


def now():
    return datetime.datetime.now().strftime('%Y-%m-%d %H:%M:%S')


def progress(name, stage, done, total, start, status):
    p = os.path.join(ROOT, 'results', '_progress', name + '.txt')
    os.makedirs(os.path.dirname(p), exist_ok=True)
    with open(p, 'w', encoding='utf-8', newline='\n') as f:
        f.write('asama: %s\nbiten/toplam: %d/%d (%.0f%%)\nbaslangic: %s\nson guncelleme: %s\n'
                'TAHMIN bitis: olculmedi (asama bazli; hiz tahmini yok)\ndurum: %s\n'
                % (stage, done, total, 100.0 * done / total, start, now(), status))


def goldbach_olean_list():
    rows = []
    for dp, dn, fn in os.walk(BUILD_DIR):
        dn.sort()
        for f in sorted(fn):
            if f.endswith('.olean'):
                p = os.path.join(dp, f)
                rel = os.path.relpath(p, BUILD_DIR).replace(os.sep, '/')
                rows.append((rel, sha256_file(p)))
    rows.sort()
    text = ''.join('%s *%s\n' % (h, r) for r, h in rows)
    return rows, text


def main():
    smoke = '--smoke' in sys.argv[1:]
    name = 'L34_post_info_smoke' if smoke else 'L34_post_info'
    files = [__file__] + [os.path.join(HERE, f) for f in ('runrec.py', 'm8c_util.py', 'statement_hash.py',
                                                         'faz5_L34_util.py')]
    rr = RunRec(name, files, seeds='0 (deterministik; seed kullanılmaz)',
                extra_env={'BUILD_DIR': BUILD_DIR, 'PKG_DIR': PKG_DIR, 'LTAR_DIR': LTAR_DIR,
                           'SRC_FREEZE': SRC_FREEZE, 'L34_RUN (salt okuma)': L34_RUN})
    start = now()
    total = 3
    progress(name, 'basladi', 0, total, start, 'calisiyor')
    M = {'experiment': name, 'smoke': smoke, 'expected': EXP, 'seed': 0}

    # ---- 2. Statement.lean + kaynak donması
    raw = open(STATEMENT, 'rb').read()
    full = sha256_bytes(raw)
    stripped = sha256_bytes(lean_rule(raw.decode('utf-8')).encode('utf-8'))
    want = sha_list(SRC_FREEZE)
    got = src_tree()
    diff = sorted(k for k in set(want) | set(got) if want.get(k) != got.get(k))
    fz_sha = sha256_file(SRC_FREEZE)
    M['m2_statement'] = {
        'statement_full_sha256': full, 'statement_full_equal_408': full == EXP['statement_full'],
        'statement_stripped_R1_R5_sha256': stripped,
        'statement_stripped_equal_408': stripped == EXP['statement_stripped'],
        'statement_freeze_entry': want.get('code/lean/Goldbach/Statement.lean'),
        'statement_full_equal_freeze_entry': want.get('code/lean/Goldbach/Statement.lean') == full,
    }
    M['m2_source_freeze'] = {
        'freeze_file_sha256': fz_sha, 'freeze_file_sha256_equal_expected': fz_sha == EXP['src_freeze_file_sha256'],
        'n_frozen': len(want), 'n_measured': len(got), 'differ': diff,
        'tree_equals_freeze': (not diff) and len(want) > 0,
    }
    rr.log('M2 Statement full', full, 'eq408', full == EXP['statement_full'])
    rr.log('M2 Statement stripped R1-R5', stripped, 'eq408', stripped == EXP['statement_stripped'])
    rr.log('M2 freeze file sha', fz_sha, 'n_frozen', len(want), 'n_measured', len(got), 'differ', diff)
    progress(name, 'olcum 2 bitti', 1, total, start, 'calisiyor')

    # ---- 3. Goldbach .olean listesi
    rows, text = goldbach_olean_list()
    lsha = sha256_bytes(text.encode('utf-8'))
    rr.write('olean_goldbach_now.txt', text)
    ref = os.path.join(L34_RUN, 'olean_check_end.txt')
    ref_b = open(ref, 'rb').read()
    n_gb = sum(1 for r, _ in rows if r.startswith('lib/lean/Goldbach'))
    M['m3_goldbach_olean'] = {
        'build_dir': BUILD_DIR, 'n_olean': len(rows), 'n_olean_lib_lean_Goldbach_prefix': n_gb,
        'list_sha256': lsha, 'equal_expected': lsha == EXP['goldbach_olean_list_sha256'],
        'n_equal_expected': len(rows) == EXP['goldbach_olean_n'],
        'l34_olean_check_end_sha256': sha256_bytes(ref_b),
        'bytes_equal_l34_olean_check_end': ref_b == text.encode('utf-8'),
        'list_file': 'olean_goldbach_now.txt',
    }
    rr.log('M3 Goldbach olean n', len(rows), 'Goldbach-prefix', n_gb, 'list_sha256', lsha,
           'eq', lsha == EXP['goldbach_olean_list_sha256'], 'bytes_eq_check_end', ref_b == text.encode('utf-8'))
    progress(name, 'olcum 3 bitti', 2, total, start, 'calisiyor')

    # ---- 1. Tüm paketler (m8c_util.provenance)
    if smoke:
        M['m1_all_packages'] = 'smoke: atlandi (ÇALIŞTIRILMADI)'
        rr.log('M1 smoke: atlandi')
    else:
        big = os.path.join(BIG_ROOT, name, rr.ts)
        os.makedirs(big, exist_ok=False)
        tsv = os.path.join(big, 'packages_olean_sha256.tsv').replace('\\', '/')
        summ_p = os.path.join(rr.dir, 'provenance_summary.json')
        progress(name, 'olcum 1 (tum paket .olean hash) calisiyor', 2, total, start, 'calisiyor')
        m8c_util.provenance(PKG_DIR, LTAR_DIR, tsv, summ_p)
        s = json.load(open(summ_p, encoding='utf-8'))
        ml = s['packages'].get('mathlib', {})
        M['m1_all_packages'] = {
            'all_packages_list_sha256': s['all_packages_list_sha256'],
            'n_olean_all': s['n_olean_all'],
            'equal_364_sha': s['all_packages_list_sha256'] == EXP['all_packages_list_sha256'],
            'equal_364_n': s['n_olean_all'] == EXP['n_olean_all'],
            'mathlib_list_sha256': ml.get('list_sha256'), 'mathlib_n_olean': ml.get('n_olean'),
            'mathlib_equal_364': ml.get('list_sha256') == EXP['mathlib_list_sha256']
                                 and ml.get('n_olean') == EXP['mathlib_n_olean'],
            'packages': {k: {'n_olean': v['n_olean'], 'list_sha256': v['list_sha256']}
                         for k, v in s['packages'].items()},
            'summary_file': 'provenance_summary.json', 'tsv_big': tsv,
            'tsv_sha256': s['out_tsv_sha256'], 'tsv_bytes': s['out_tsv_bytes'],
        }
        with open(os.path.join(rr.dir, 'big_files.txt'), 'w', encoding='utf-8', newline='\n') as f:
            f.write('%s\t%d\t%s\n' % (tsv, s['out_tsv_bytes'], s['out_tsv_sha256']))
        rr.log('M1 all packages n', s['n_olean_all'], 'list_sha256', s['all_packages_list_sha256'],
               'eq364', M['m1_all_packages']['equal_364_sha'], M['m1_all_packages']['equal_364_n'])
        rr.log('M1 mathlib', ml.get('n_olean'), ml.get('list_sha256'))
    M['all_equal'] = bool(
        M['m2_statement']['statement_full_equal_408'] and M['m2_statement']['statement_stripped_equal_408']
        and M['m2_source_freeze']['tree_equals_freeze'] and M['m2_source_freeze']['freeze_file_sha256_equal_expected']
        and M['m3_goldbach_olean']['equal_expected'] and M['m3_goldbach_olean']['n_equal_expected']
        and (smoke or (M['m1_all_packages']['equal_364_sha'] and M['m1_all_packages']['equal_364_n'])))
    rr.log('ALL_EQUAL', M['all_equal'])
    rr.finish(M)
    progress(name, 'bitti', total, total, start, 'bitti')


if __name__ == '__main__':
    main()
