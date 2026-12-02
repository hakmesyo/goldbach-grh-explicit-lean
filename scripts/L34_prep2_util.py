"""L34 hazirlik turu 2 yardimcilari (kayit degil; K5 yorum temizligi, betik arsivi, gelistirme listesi, bilgi olcumleri).

Kullanim (proje kokunden):
  <data>/venv/Scripts/python.exe -B code/scripts/L34_prep2_util.py <alt komut> ...

Alt komutlar
  snapshot-tree <big_dir> <out_sha_list>
      code/lean kaynak agacinin (L34_prep_util.tree kapsami) duzenleme ONCESI tam kopyasi -> <big_dir>/pre_edit/<rel>;
      sha listesi -> <out_sha_list>. Hedef varsa durur (uzerine yazilmaz).
  snapshot-files <big_dir> <out_sha_list> <rel ...>
      verilen dosyalarin (betikler) degisiklik ONCESI kopyalari -> <big_dir>/<rel>; sha listesi. Hedef varsa durur.
  rprime <pre_edit_dir> <out_txt> <out_json>
      Agacta sha'si on-kopyadan farkli olan HER dosya icin R' kurali (faz5_iplus2_util.rule_Rprime, degistirilmeden;
      R1-R5, dize sabitleri kod) ile yorumsuz metin esitligi; eklenen/silinen dosya yok olmali. Exit 0 = hepsi esit.
  devtopo <out_list> <rel ...>
      verilen dosyalarin modullerinin ters-import kapanisi (Goldbach/** icindeki BUTUN moduller, *Axioms ve Pilot dahil),
      bagimliliklar once; kok `Goldbach` listede yok (ayri derlenir).
  shapatch <file> <old_snippet_file> <new_snippet_file>
      <file> icinde <old_snippet> TAM 1 kez gecmeli; degisiklik bellekte uygulanir, dosya YAZILMAZ; yeni sha yazdirilir
      (on kayit eki "once ek, sonra degisiklik" icin: yeni sha degisiklikten ONCE bilinir).
  sha <file ...>
      sha256 (bilgi).
  info <run> <out_json> [<dev_check_out> <a2_check_rerun_out>]
      K3/K4 bilgi olcumleri: Mathlib .olean liste sha'si (faz5_L34_util.mathlib_list_sha, #364 ile), Compose (i+) blok
      sha'si (faz5_iplus2_util.extract_block; Asama 2 kaydi d331fd85... ile), axscan sayilarinin uzlastirilmasi.
  runlog <out_prefix> <cwd> <komut ...>
      komutu calistirir; ham stdout/stderr -> <out_prefix>.out/.err, cikis/sure -> <out_prefix>.meta.json (uzerine yazmaz).
Deterministik; rastgelelik yok.
"""
import hashlib
import json
import os
import re
import shutil
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from faz5_iplus2_util import rule_Rprime, import_graph, rev_closure  # noqa: E402 (degistirilmeden)
from faz5_iplus2_util import extract_block as iplus_extract_block  # noqa: E402
from L34_prep_util import tree, sha_lines  # noqa: E402 (degistirilmeden)

ROOT = os.path.abspath(os.path.join(HERE, '..', '..')).replace('\\', '/')
LEAN = ROOT + '/code/lean'
EXPECT_MATHLIB = '4ff47481f84e7410951164f24507ff6dbfe7a3a183b6890b0210c454f80eb585'  # claims #364
A2_RUN = ROOT + '/results/faz5_iplus2/20261201-135324'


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


def copy_new(src, dst):
    if os.path.exists(dst):
        raise SystemExit('hedef zaten var (uzerine yazilmaz): ' + dst)
    os.makedirs(os.path.dirname(dst), exist_ok=True)
    shutil.copyfile(src, dst)


def cmd_snapshot_tree(big, out_list):
    t = tree()
    for rel in sorted(t):
        copy_new(os.path.join(ROOT, rel), os.path.join(big, 'pre_edit', rel))
    write(out_list, sha_lines(t))
    bad = [rel for rel in t if sha_file(os.path.join(big, 'pre_edit', rel)) != t[rel]]
    print('L34PREP2_SNAPSHOT_TREE n=%d copy_mismatch=%d list_sha=%s' % (len(t), len(bad), sha_file(out_list)))
    sys.exit(0 if not bad else 1)


def cmd_snapshot_files(big, out_list, rels):
    d = {}
    for rel in rels:
        copy_new(os.path.join(ROOT, rel), os.path.join(big, rel))
        d[rel] = sha_file(os.path.join(ROOT, rel))
        if sha_file(os.path.join(big, rel)) != d[rel]:
            raise SystemExit('kopya sha farkli: ' + rel)
    write(out_list, sha_lines(d))
    print('L34PREP2_SNAPSHOT_FILES n=%d list_sha=%s' % (len(d), sha_file(out_list)))


def cmd_rprime(pre_dir, out_txt, out_json):
    import difflib
    now = tree()
    pre = {}
    for dp, dn, fn in os.walk(os.path.join(pre_dir, 'code', 'lean')):
        for f in fn:
            p = os.path.join(dp, f)
            pre[os.path.relpath(p, pre_dir).replace(os.sep, '/')] = sha_file(p)
    added = sorted(set(now) - set(pre))
    removed = sorted(set(pre) - set(now))
    changed = sorted(k for k in now if k in pre and now[k] != pre[k])
    rows = ['L34 hazirlik-2: K5 yorum temizligi, R\' kurali (R1-R5; dize sabitleri kod) ile yorumsuz metin esitligi',
            'on-kopya: ' + pre_dir, 'eklenen: %s' % added, 'silinen: %s' % removed, 'degisen: %d dosya' % len(changed), '']
    res = {'added': added, 'removed': removed, 'changed': changed, 'files': {}}
    allok = not added and not removed
    for rel in changed:
        o = read(os.path.join(pre_dir, rel))
        n = read(os.path.join(ROOT, rel))
        ro, rn = rule_Rprime(o), rule_Rprime(n)
        ok = ro == rn
        rec = {'full_sha_before': sha_bytes(o.encode('utf-8')), 'full_sha_after': sha_bytes(n.encode('utf-8')),
               'stripped_sha_before': sha_bytes(ro.encode('utf-8')), 'stripped_sha_after': sha_bytes(rn.encode('utf-8')),
               'stripped_equal': ok,
               'n_full_lines_changed': sum(1 for l in difflib.unified_diff(o.split('\n'), n.split('\n'), lineterm='', n=0)
                                           if l[:1] in '+-' and l[:3] not in ('+++', '---'))}
        res['files'][rel] = rec
        rows.append('== ' + rel)
        for k in ['full_sha_before', 'full_sha_after', 'stripped_sha_before', 'stripped_sha_after', 'n_full_lines_changed']:
            rows.append('  %s: %s' % (k, rec[k]))
        rows.append('  SONUC (yalniz yorum; yorumsuz metin esit): %s' % ok)
        if not ok:
            for l in difflib.unified_diff(ro.split('\n'), rn.split('\n'), lineterm='', n=0):
                rows.append('    ' + l)
        rows.append('')
        allok = allok and ok
    res['all_ok'] = allok
    rows.append('HEPSI: %s' % allok)
    write(out_txt, '\n'.join(rows) + '\n')
    write(out_json, json.dumps(res, indent=1) + '\n')
    print('L34PREP2_RPRIME changed=%d added=%d removed=%d all_ok=%s' % (len(changed), len(added), len(removed), allok))
    sys.exit(0 if allok else 1)


def cmd_devtopo(out_list, rels):
    g = import_graph(LEAN)
    seeds = [rel[len('code/lean/'):-5].replace('/', '.') for rel in rels]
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
    print('L34PREP2_DEVTOPO n=%d (of %d modules in code/lean) seeds=%s' % (len(order), len(g), seeds))


def cmd_shapatch(path, old_f, new_f):
    t = read(path)
    old, new = read(old_f), read(new_f)
    n = t.count(old)
    if n != 1:
        raise SystemExit('eski parca %d kez geciyor (1 olmali)' % n)
    print('L34PREP2_SHAPATCH file=%s old_sha=%s new_sha=%s' % (path, sha_bytes(t.encode('utf-8')),
                                                               sha_bytes(t.replace(old, new).encode('utf-8'))))


def cmd_info(run, out_json, dev_check=None, a2_rerun=None):
    from faz5_L34_util import mathlib_list_sha
    res = {}
    n, s = mathlib_list_sha()
    res['K3_mathlib'] = {'n_olean': n, 'list_sha256': s, 'expected_claims_364': EXPECT_MATHLIB, 'equal': s == EXPECT_MATHLIB}
    comp = read(os.path.join(LEAN, 'Goldbach', 'Cert', 'Compose.lean'))
    blk = iplus_extract_block(comp)
    cm = json.loads(read(os.path.join(A2_RUN, 'cert', 'cert_metrics.json')))
    a2m = json.loads(read(os.path.join(A2_RUN, 'metrics.json')))
    hb = sha_bytes(blk.encode('utf-8')) if blk else None
    res['K3_compose_block'] = {'block_found': blk is not None, 'block_sha256_now': hb,
                               'a2_generator_block_sha256': cm.get('compose_block_sha256'),
                               'equal_to_a2_generator': hb == cm.get('compose_block_sha256'),
                               'n_lines': None if blk is None else blk.count('\n'),
                               'a2_metrics_h': a2m.get('h_values') or a2m.get('values', {}).get('compose_block')}
    if dev_check and a2_rerun:
        def grab(p, tag):
            for line in read(p).splitlines():
                q = line.split('\t')
                if q[0] == tag:
                    return q[1:]
            return None
        ax = grab(dev_check, 'L34_AXSCAN')
        au = grab(a2_rerun, 'IP2_AUDIT')
        a2rec = grab(os.path.join(A2_RUN, 'out', 'check.out'), 'IP2_AUDIT')
        res['K4_axscan'] = {'dev_l34_axscan_fields': ax, 'a2_check_rerun_now_IP2_AUDIT': au,
                            'a2_record_IP2_AUDIT': a2rec,
                            'note': 'IP2_AUDIT scope: Goldbach* modules + constants of the check file itself (none => true); '
                                    'L34_AXSCAN (#l34_axscan): Goldbach* modules only (include_this_file=false).'}
    write(out_json, json.dumps(res, indent=1, ensure_ascii=False) + '\n')
    print('L34PREP2_INFO ' + json.dumps({'mathlib_equal': res['K3_mathlib']['equal'],
                                         'block_equal': res['K3_compose_block']['equal_to_a2_generator']}))


def cmd_runlog(prefix, cwd, cmd):
    """runs <cmd> in <cwd>; raw stdout/stderr (CR removed) -> <prefix>.out / <prefix>.err; exit code, seconds, command ->
    <prefix>.meta.json. Refuses to overwrite."""
    import subprocess
    import time
    for ext in ('.out', '.err', '.meta.json'):
        if os.path.exists(prefix + ext):
            raise SystemExit('exists (no overwrite): ' + prefix + ext)
    env = dict(os.environ)
    env['PATH'] = os.path.expanduser('~/.elan/bin') + os.pathsep + env.get('PATH', '')
    t0 = time.time()
    r = subprocess.run(cmd, cwd=cwd, capture_output=True, env=env)
    dt = round(time.time() - t0)
    os.makedirs(os.path.dirname(os.path.abspath(prefix)), exist_ok=True)
    for ext, b in (('.out', r.stdout), ('.err', r.stderr)):
        with open(prefix + ext, 'wb') as f:
            f.write(b.replace(b'\r', b''))
    write(prefix + '.meta.json', json.dumps({'cwd': cwd, 'command': cmd, 'exit': r.returncode, 'seconds': dt,
                                             'stdout_sha256': sha_file(prefix + '.out'),
                                             'stderr_bytes': os.path.getsize(prefix + '.err')}, indent=1) + '\n')
    print('L34PREP2_RUNLOG exit=%d seconds=%d %s' % (r.returncode, dt, prefix))
    sys.exit(r.returncode)


def main():
    a = sys.argv[1:]
    if not a:
        raise SystemExit(__doc__)
    c = a[0]
    if c == 'snapshot-tree':
        cmd_snapshot_tree(a[1], a[2])
    elif c == 'snapshot-files':
        cmd_snapshot_files(a[1], a[2], a[3:])
    elif c == 'rprime':
        cmd_rprime(a[1], a[2], a[3])
    elif c == 'devtopo':
        cmd_devtopo(a[1], a[2:])
    elif c == 'shapatch':
        cmd_shapatch(a[1], a[2], a[3])
    elif c == 'sha':
        for p in a[1:]:
            print(sha_file(p), p)
    elif c == 'info':
        cmd_info(*a[1:5])
    elif c == 'runlog':
        cmd_runlog(a[1], a[2], a[3:])
    else:
        raise SystemExit('bilinmeyen alt komut ' + c)


if __name__ == '__main__':
    main()
