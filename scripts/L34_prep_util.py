"""L34 hazirlik turu yardimcilari (kaynak duzeltmeleri oncesi/sonrasi; kayit degil, gelistirme + donma).

Kullanim (proje kokunden):
  <data>/venv/Scripts/python.exe -B code/scripts/L34_prep_util.py <alt komut> ...

Alt komutlar
  snapshot <big_base_dir> <out_sha_list>
      Duzenlenecek dosyalarin (EDIT_FILES) duzenleme ONCESI kopyalari -> <big_base_dir>/<rel yol>;
      code/lean kaynak agacinin (*.lean, lakefile*, lean-toolchain, lake-manifest.json; .lake haric) sha listesi -> <out_sha_list>.
  rprime <big_base_dir> <out_txt>
      Her EDIT_FILES dosyasi icin: tam metin sha (once/sonra), R' kurali (statement_hash.py R1-R5; dize sabitleri kod sayilir;
      faz5_iplus2_util.rule_Rprime, degistirilmeden kullanilir) ile yorumsuz metin sha (once/sonra), esitlik; esit degilse
      unified diff (yalniz yorumsuz metin). T2 dosyalari (TheoremA, Compose) icin beklenen fark: yalniz yeniden adlandirma ve
      alias satirlari; betik bu farki MEKANIK denetler: eski yorumsuz metinde eski adlar yeni adlarla degistirilip
      alias satirlari eklendiginde yeni yorumsuz metin elde edilmeli.
  freeze <out_sha_list> [paths ...]
      code/lean kaynak agacinin sha listesi (snapshot ile ayni kapsam) -> <out_sha_list>; ek yollar verilirse onlarin sha'si.
  verify <sha_list>
      Listedeki her dosyanin sha'sini yeniden olcer; esit/degil.
Deterministik; rastgelelik yok.
"""
import difflib
import hashlib
import os
import shutil
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from faz5_iplus2_util import rule_Rprime  # noqa: E402  (degistirilmeden kullanilir)

ROOT = os.path.abspath(os.path.join(HERE, '..', '..')).replace('\\', '/')
LEAN = ROOT + '/code/lean'

EDIT_FILES = [
    'code/lean/Goldbach/TheoremA.lean',
    'code/lean/Goldbach/Cert/Compose.lean',
    'code/lean/Goldbach/Hypotheses.lean',
    'code/lean/Goldbach/Elementary/Chebyshev.lean',
    'code/lean/Goldbach/Analytic/VarAssembly.lean',
]
# T2 (<internal> 20261201-1600): eski ad -> yeni ad (yalniz bu dosyalarda bildirim; *Axioms dosyalari degismez)
RENAMES = {
    'code/lean/Goldbach/TheoremA.lean': [
        ('C_A6sharp_coarse_le_C_A', 'C_A6sharp_coarse_le_C_A_v13'),
        ('C_A6sharp_le_C_A', 'C_A6sharp_le_C_A_v13'),
        ('C_A_sub_A6sharp_coarse', 'C_A_v13_sub_A6sharp_coarse'),
    ],
    'code/lean/Goldbach/Cert/Compose.lean': [
        ('C_le_C_A_of_step2b', 'C_le_C_A_v13_of_step2b'),
    ],
}


def sha_bytes(b):
    return hashlib.sha256(b).hexdigest()


def sha_file(p):
    with open(p, 'rb') as f:
        return sha_bytes(f.read())


def read(p):
    with open(p, 'rb') as f:
        return f.read().decode('utf-8')


def write(p, s):
    os.makedirs(os.path.dirname(os.path.abspath(p)), exist_ok=True)
    with open(p, 'w', encoding='utf-8', newline='\n') as f:
        f.write(s)


def tree(lean_dir=LEAN):
    out = {}
    for dp, dn, fn in os.walk(lean_dir):
        dn[:] = sorted(d for d in dn if d != '.lake')
        for f in sorted(fn):
            if f.endswith('.lean') or f.startswith('lakefile') or f in ('lean-toolchain', 'lake-manifest.json'):
                p = os.path.join(dp, f)
                rel = 'code/lean/' + os.path.relpath(p, lean_dir).replace(os.sep, '/')
                out[rel] = sha_file(p)
    return out


def sha_lines(d):
    return ''.join('%s *%s\n' % (d[k], k) for k in sorted(d))


def cmd_snapshot(big_base, out_list):
    for rel in EDIT_FILES:
        dst = os.path.join(big_base, rel)
        os.makedirs(os.path.dirname(dst), exist_ok=True)
        if os.path.exists(dst):
            raise SystemExit('snapshot zaten var (uzerine yazilmaz): ' + dst)
        shutil.copyfile(os.path.join(ROOT, rel), dst)
    t = tree()
    write(out_list, sha_lines(t))
    print('L34PREP_SNAPSHOT files=%d tree=%d' % (len(EDIT_FILES), len(t)))


def renamed_expected(old_stripped, rel):
    """Mechanical expectation for T2 files: identifiers renamed (whole-word), plus the alias lines."""
    import re
    s = old_stripped
    for a, b in RENAMES.get(rel, []):
        s = re.sub(r'(?<![A-Za-z0-9_\'.])' + re.escape(a) + r'(?![A-Za-z0-9_\'!?])', b, s)
    return s


def cmd_rprime(big_base, out_txt):
    import re
    lines = ['L34 hazirlik: R\' kurali (statement_hash.py R1-R5; dize sabitleri kod) ile yorumsuz metin karsilastirmasi',
             'taban: ' + big_base, '']
    allok = True
    for rel in EDIT_FILES:
        o = read(os.path.join(big_base, rel))
        n = read(os.path.join(ROOT, rel))
        ro, rn = rule_Rprime(o), rule_Rprime(n)
        rec = {'full_sha_before': sha_bytes(o.encode('utf-8')), 'full_sha_after': sha_bytes(n.encode('utf-8')),
               'stripped_sha_before': sha_bytes(ro.encode('utf-8')), 'stripped_sha_after': sha_bytes(rn.encode('utf-8'))}
        lines.append('== ' + rel)
        for k in ['full_sha_before', 'full_sha_after', 'stripped_sha_before', 'stripped_sha_after']:
            lines.append('  %s: %s' % (k, rec[k]))
        if rel in RENAMES:
            exp = renamed_expected(ro, rel)
            # alias lines: code lines of the new text that are not in the mechanically renamed old text
            dl = list(difflib.unified_diff(exp.split('\n'), rn.split('\n'), lineterm='', n=0))
            # bos satirlar (alias blogunun ayraci) kod degildir; ilk calistirmada (source_edit_rprime.txt) sayilmisti,
            # duzeltme sonrasi cikti source_edit_rprime_v2.txt
            added_all = [l[1:] for l in dl if l.startswith('+') and not l.startswith('+++')]
            removed_all = [l[1:] for l in dl if l.startswith('-') and not l.startswith('---')]
            added = [l for l in added_all if l.strip()]
            removed = [l for l in removed_all if l.strip()]
            lines.append('  bos satir farki (bilgi): eklenen %d, silinen %d' % (len(added_all) - len(added),
                                                                              len(removed_all) - len(removed)))
            alias_re = re.compile(r'^@\[deprecated (\S+) \(since := "2026-12-01"\)\] alias (\S+) := (\S+)$')
            alias_ok = True
            got_alias = set()
            for l in added:
                m = alias_re.match(l)
                if not m or m.group(1) != m.group(3):
                    alias_ok = False
                else:
                    got_alias.add((m.group(2), m.group(3)))
            want_alias = {(a, b) for a, b in RENAMES[rel]}
            ok = (not removed) and alias_ok and got_alias == want_alias
            lines.append('  kural: eski yorumsuz metin + mekanik yeniden adlandirma + yalniz alias satirlari = yeni yorumsuz metin')
            lines.append('  eklenen kod satirlari (yeniden adlandirma sonrasi fark):')
            lines.extend('    + ' + l for l in added)
            lines.append('  silinen kod satirlari: %d' % len(removed))
            lines.extend('    - ' + l for l in removed)
            lines.append('  alias kumesi beklenenle esit: %s' % (got_alias == want_alias))
            lines.append('  SONUC (yalniz T2 yeniden adlandirma + alias): %s' % ok)
        else:
            ok = ro == rn
            lines.append('  kural: yorumsuz metin esit (yalniz yorum degisti)')
            if not ok:
                for l in difflib.unified_diff(ro.split('\n'), rn.split('\n'), lineterm='', n=0):
                    lines.append('    ' + l)
            lines.append('  SONUC (yalniz yorum): %s' % ok)
        allok = allok and ok
        lines.append('')
    lines.append('HEPSI: %s' % allok)
    write(out_txt, '\n'.join(lines) + '\n')
    print('L34PREP_RPRIME all_ok=%s' % allok)
    sys.exit(0 if allok else 1)


def cmd_freeze(out_list, extra):
    if extra:
        d = {}
        for p in extra:
            ap = p if os.path.isabs(p) else os.path.join(ROOT, p)
            rel = os.path.relpath(ap, ROOT).replace(os.sep, '/')
            d[rel] = sha_file(ap)
    else:
        d = tree()
    write(out_list, sha_lines(d))
    print('L34PREP_FREEZE n=%d sha_of_list=%s' % (len(d), sha_bytes(sha_lines(d).encode('utf-8'))))


def cmd_verify(lst):
    bad = []
    n = 0
    for line in read(lst).splitlines():
        if not line.strip() or line.startswith('#'):
            continue
        h, rel = line.split(' *', 1)
        n += 1
        p = os.path.join(ROOT, rel)
        if not os.path.exists(p) or sha_file(p) != h:
            bad.append(rel)
    print('L34PREP_VERIFY n=%d mismatches=%d %s' % (n, len(bad), bad))
    sys.exit(0 if not bad else 1)


def cmd_devtopo(out_list):
    """Gelistirme derlemesi listesi: EDIT_FILES modullerinin ters-import kapanisi (Goldbach/** icindeki BUTUN moduller,
    kok kapanisi disindaki *Axioms dosyalari dahil), bagimliliklar once; kok `Goldbach` listede yok (ayri derlenir)."""
    from faz5_iplus2_util import import_graph, rev_closure
    g = import_graph(LEAN)
    seeds = [rel[len('code/lean/'):-5].replace('/', '.') for rel in EDIT_FILES]
    clos = rev_closure(g, seeds)
    clos.discard('Goldbach')
    order, seen = [], set()
    sys.setrecursionlimit(10000)

    def visit(m):
        if m in seen or m not in g:
            return
        seen.add(m)
        for d in g[m]:
            visit(d)
        if m in clos:
            order.append(m)
    for m in sorted(clos):
        visit(m)
    write(out_list, '\n'.join(order) + '\n')
    print('L34PREP_DEVTOPO n=%d (of %d modules in code/lean)' % (len(order), len(g)))


def main():
    a = sys.argv[1:]
    if not a:
        raise SystemExit(__doc__)
    if a[0] == 'devtopo':
        cmd_devtopo(a[1])
    elif a[0] == 'snapshot':
        cmd_snapshot(a[1], a[2])
    elif a[0] == 'rprime':
        cmd_rprime(a[1], a[2])
    elif a[0] == 'freeze':
        cmd_freeze(a[1], a[2:])
    elif a[0] == 'verify':
        cmd_verify(a[1])
    else:
        raise SystemExit('bilinmeyen alt komut ' + a[0])


if __name__ == '__main__':
    main()
