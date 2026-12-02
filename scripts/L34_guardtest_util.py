"""L34 ek kuru sinama (guardtest) -- definitions.md Surum 1.5g (O3), critic 20261201-1900 bolum 2.

Hazirlik araci (L34 olcut betigi DEGIL; donmus betikler degistirilmez, yalniz ice aktarilir ya da cagrilir).
Python: <data>/venv/Scripts/python.exe -B code/scripts/L34_guardtest_util.py <alt komut> <res> <big>
  <res> = results/L34_prep2/20261201-160840/guardtest (yoksa olusturulur; varsa init reddeder)
  <big> = <data>/results_big/L34_prep2/20261201-160840/guardtest

Alt komutlar (sirayla):
  init    <res> <big>   klasorleri olusturur (varsa reddeder); env.txt, seeds.txt
  btests  <res> <big>   (b) sentetik agaclar: kontrol (degismemis kopya) true; Statement fazladan literal, TheoremA alias
                        disi kod satiri, Compose alias satiri silinmis -> false. def listesi: kontrol true; Statement ve
                        Hypotheses'e sentetik def -> equal false (faz5_L34_util.def_names_in / cmd_mkcheck real, ROOT sentetik)
  pilot   <res> <big>   Pilot import etmeyen denetim girdisi (import Goldbach + check_body + #l34_axscan) Lean ile kosulur;
                        axscan_ok(need_pilot=True) -> false beklenir; kontrol: attempt2 dry_pilot.out -> true
  guards  <res> <big>   faz5_L34_run.sh --phase build: (i) prereg yok -> exit 4 + FAILED; (ii) prereg sha yanlis -> exit 4
                        + FAILED; (iii) ayni faz tekrar -> exit 2. Her cagridan once/sonra .lake/build listesi ve sha'lari.
  report  <res>         result.txt + result_sha256.txt (ozet; beklenen/gozlenen)
Deterministik; rastgelelik yok (seed=0 yalniz kaydedilir). Hicbir cikti dosyasinin uzerine yazilmaz.
"""
import hashlib
import json
import os
import platform
import shutil
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import faz5_L34_util as U  # noqa: E402 (donmus; degistirilmeden ice aktarilir)

ROOT = U.ROOT
BASH = r'C:\Program Files\Git\usr\bin\bash.exe'
LAKE = '<user-home>/.elan/bin/lake.exe'
BUILD_DIR = U.BUILD_DIR
PROGRESS_PREP2 = ROOT + '/results/_progress/L34_prep2.txt'
PROGRESS_ME = ROOT + '/results/_progress/L34_guardtest.txt'
DRY_PILOT_OUT = '<data>/results_big/L34_prep2/20261201-160840/attempt2/dry/dry_pilot.out'
G = U._G


def now():
    return time.strftime('%Y-%m-%d %H:%M:%S')


def sha_b(b):
    return hashlib.sha256(b).hexdigest()


def log(res, msg):
    U.append(os.path.join(res, 'log.txt'), '%s %s\n' % (now(), msg))
    print(msg)


def progress(stage, status):
    U.write(PROGRESS_ME, 'deney: L34 ek kuru sinama (guardtest; Surum 1.5g O3)\nasama: %s\nson guncelleme: %s\n'
                         'TAHMIN bitis: - (alt komutlar kisa)\ndurum: %s\n' % (stage, now(), status))


def no_overwrite(p):
    if os.path.exists(p):
        raise SystemExit('output exists (no overwrite): ' + p)


# ------------------------------------------------------------------ init
def cmd_init(res, big):
    if os.path.exists(res):
        raise SystemExit('guardtest folder exists (no overwrite): ' + res)
    os.makedirs(res)
    os.makedirs(big, exist_ok=True)
    files = ['code/scripts/L34_guardtest_util.py', 'code/scripts/faz5_L34_run.sh', 'code/scripts/faz5_L34_util.py',
             'code/scripts/faz5_L34_check_body.lean', 'code/scripts/L34_prep_util.py', 'code/scripts/faz5_iplus2_util.py',
             'code/scripts/m8a_util.py']
    lines = ['started: ' + now(), 'python: ' + sys.version.replace('\n', ' '), 'executable: ' + sys.executable,
             'platform: ' + platform.platform(), 'cwd: ' + os.getcwd(),
             'scripts_freeze list sha256: ' + U.sha_file(U.SCRIPTS_FREEZE),
             'source_freeze list sha256: ' + U.sha_file(U.SRC_FREEZE), '--- code sha256:']
    lines += ['%s  %s' % (U.sha_file(os.path.join(ROOT, f)), f) for f in files]
    U.write(os.path.join(res, 'env.txt'), '\n'.join(lines) + '\n')
    U.write(os.path.join(res, 'seeds.txt'), 'seed=0 (recorded only; deterministic, no randomness)\n')
    log(res, 'init ok res=%s big=%s' % (res, big))
    progress('init', 'calisiyor')


# ------------------------------------------------------------------ (b) and def lists
def copy_tree(dst_lean):
    U._copy_tree(dst_lean)  # donmus fonksiyon: kaynak agacinin (src_tree kapsami) kopyasi


def replace_once_in_code(text, a, b):
    """replace the single code occurrence of <a> (comments blanked for the count); returns (new_text, n_code)."""
    blank = U.code_blank(text)
    n = blank.count(a)
    if n != 1:
        return text, n
    i = blank.index(a)
    t = text.replace('\r\n', '\n').replace('\r', '\n')
    return t[:i] + b + t[i + len(a):], n


def summarize_b(r, rel):
    pf = r['per_file'].get(rel, {})
    return {'b_ok': r['b_ok'], 'set_ok': r['set_ok'], 'rules_ok': r['rules_ok'],
            'failed_files': sorted(k for k, v in r['per_file'].items() if not v['ok']),
            'unexpected_changed': r['unexpected_changed'], 'missing_changed': r['missing_changed'],
            'file_rule': pf.get('rule'), 'file_ok': pf.get('ok'),
            'file_detail': {k: v for k, v in pf.items() if k in ('added_code_lines', 'removed_code_lines', 'alias_set_ok',
                                                                 'asama2_end_sha_ok', 'base_sha_ok', 'base_count_old_lit',
                                                                 'expected_count')}}


def cmd_btests(res, big):
    out = os.path.join(res, 'btests.json')
    no_overwrite(out)
    d = os.path.join(big, 'btrees')
    no_overwrite(d)
    progress('btests', 'calisiyor')
    R = {}
    # control: unchanged copy of the frozen tree -> (b) true (with_freeze=False: the copy is not at LEAN; set + rules)
    c0 = os.path.join(d, 'tree_control', 'code', 'lean')
    copy_tree(c0)
    r0 = U.b_source_tree(c0, with_freeze=False)
    R['b_control_unchanged_copy'] = dict(summarize_b(r0, G + 'Statement.lean'), expected=True, ok=r0['b_ok'] is True)
    U.wjson(os.path.join(d, 'b_control.json'), r0)
    # control 2: the real tree with the freeze (what the check phase computes)
    rr = U.b_source_tree(U.LEAN, with_freeze=True)
    R['b_control_real_tree_with_freeze'] = dict(summarize_b(rr, G + 'Statement.lean'),
                                                tree_equals_freeze=rr.get('tree_equals_freeze'), expected=True,
                                                ok=rr['b_ok'] is True)
    U.wjson(os.path.join(d, 'b_control_real.json'), rr)
    # (1) Statement: one extra literal change in code (22737 / 100000 -> 22738 / 100000, D1_BMOR) -> false
    m1 = os.path.join(d, 'tree_statement_extra_literal', 'code', 'lean')
    copy_tree(m1)
    p = os.path.join(m1, 'Goldbach', 'Statement.lean')
    t, n = replace_once_in_code(U.read(p), '22737 / 100000', '22738 / 100000')
    U.write(p, t)
    r1 = U.b_source_tree(m1, with_freeze=False)
    R['b_statement_extra_literal'] = dict(summarize_b(r1, G + 'Statement.lean'), mutation='Statement.lean: code '
                                          '`22737 / 100000` -> `22738 / 100000` (D1_BMOR)', n_code_occurrences=n,
                                          expected=False, ok=(n == 1 and r1['b_ok'] is False and r1['set_ok'] is True
                                                              and r1['per_file'][G + 'Statement.lean']['ok'] is False))
    U.wjson(os.path.join(d, 'b_statement_extra_literal.json'), r1)
    # (2) TheoremA: one non-alias code line after the first 2026-12-01 alias line -> false
    m2 = os.path.join(d, 'tree_theoremA_extra_code_line', 'code', 'lean')
    copy_tree(m2)
    p = os.path.join(m2, 'Goldbach', 'TheoremA.lean')
    lines = U.read(p).replace('\r\n', '\n').split('\n')
    idx = [i for i, l in enumerate(lines) if U.ALIAS_RE.match(l) and '2026-12-01' in l]
    extra = 'theorem l34_guard_extra_line : (1 : ℕ) = 1 := rfl'
    if idx:
        lines.insert(idx[-1] + 1, extra)
    U.write(p, '\n'.join(lines))
    r2 = U.b_source_tree(m2, with_freeze=False)
    R['b_theoremA_non_alias_line'] = dict(summarize_b(r2, G + 'TheoremA.lean'), mutation='TheoremA.lean: line `%s` '
                                          'inserted after the last 2026-12-01 alias line (line %s of the copy)' %
                                          (extra, (idx[-1] + 2) if idx else None), n_alias_lines_found=len(idx),
                                          expected=False, ok=(len(idx) == 3 and r2['b_ok'] is False and r2['set_ok'] is True
                                                              and r2['per_file'][G + 'TheoremA.lean']['ok'] is False))
    U.wjson(os.path.join(d, 'b_theoremA_non_alias_line.json'), r2)
    # (3) Compose: the alias line deleted -> false
    m3 = os.path.join(d, 'tree_compose_alias_deleted', 'code', 'lean')
    copy_tree(m3)
    p = os.path.join(m3, 'Goldbach', 'Cert', 'Compose.lean')
    lines = U.read(p).replace('\r\n', '\n').split('\n')
    idx = [i for i, l in enumerate(lines) if U.ALIAS_RE.match(l) and '2026-12-01' in l]
    removed = [lines[i] for i in idx]
    lines = [l for i, l in enumerate(lines) if i not in idx]
    U.write(p, '\n'.join(lines))
    r3 = U.b_source_tree(m3, with_freeze=False)
    R['b_compose_alias_deleted'] = dict(summarize_b(r3, G + 'Cert/Compose.lean'),
                                        mutation='Compose.lean: alias line(s) deleted: %s' % removed,
                                        n_alias_lines_deleted=len(idx), expected=False,
                                        ok=(len(idx) == 1 and r3['b_ok'] is False and r3['set_ok'] is True
                                            and r3['per_file'][G + 'Cert/Compose.lean']['ok'] is False))
    U.wjson(os.path.join(d, 'b_compose_alias_deleted.json'), r3)
    # def lists: frozen def_names_in (reads under U.ROOT) on a synthetic root; criterion expression of metrics_check
    # (f_prime_expr_eqv, def-list part: len(dl) == len(DEF_LISTS) and all(v['equal'])) evaluated on cmd_mkcheck output
    real_root = U.ROOT

    def deflists_on(root_dir, tag):
        U.ROOT = root_dir
        try:
            lean_out = os.path.join(d, 'mkcheck_%s.lean' % tag)
            json_out = os.path.join(d, 'mkcheck_%s.json' % tag)
            U.cmd_mkcheck('real', lean_out, json_out)
            meta = U.rjson(json_out)
        finally:
            U.ROOT = real_root
        dl = meta.get('def_lists') or {}
        crit_part = len(dl) == len(U.DEF_LISTS) and all(v.get('equal') for v in dl.values())
        return {rel: {'equal': v['equal'], 'extra_found': [x for x in v['found'] if x not in v['expected']],
                      'missing': [x for x in v['expected'] if x not in v['found']]} for rel, v in dl.items()}, crit_part
    ctrl_root = os.path.join(d, 'tree_control')
    dl0, c0ok = deflists_on(ctrl_root, 'control')
    R['deflist_control_unchanged_copy'] = {'def_lists': dl0, 'criterion_part': c0ok, 'expected': True, 'ok': c0ok is True}
    for rel, tag in ((G + 'Statement.lean', 'statement'), (G + 'Hypotheses.lean', 'hypotheses')):
        root_m = os.path.join(d, 'tree_deflist_%s' % tag)
        copy_tree(os.path.join(root_m, 'code', 'lean'))
        p = os.path.join(root_m, rel)
        t = U.read(p).replace('\r\n', '\n')
        add = '\nnamespace L34Guard\ndef l34GuardExtra : ℕ := 0\nend L34Guard\n'
        U.write(p, t + add)
        dlm, cmok = deflists_on(root_m, tag)
        R['deflist_extra_def_' + tag] = {'mutation': '%s: appended `def l34GuardExtra : ℕ := 0` (namespace L34Guard)' % rel,
                                         'def_lists': dlm, 'criterion_part': cmok, 'expected': False,
                                         'ok': cmok is False and dlm[rel]['equal'] is False
                                         and dlm[rel]['extra_found'] == ['l34GuardExtra']}
    R['all_ok'] = all(v['ok'] for v in R.values() if isinstance(v, dict))
    U.wjson(out, R)
    log(res, 'btests ' + json.dumps({k: (v['ok'] if isinstance(v, dict) else v) for k, v in R.items()}))
    progress('btests bitti', 'calisiyor')


# ------------------------------------------------------------------ pilot > 0
def cmd_pilot(res, big):
    out = os.path.join(res, 'pilot.json')
    no_overwrite(out)
    progress('pilot (Lean, ~20 s)', 'calisiyor')
    lean_file = os.path.join(big, 'nopilot_check.lean')
    no_overwrite(lean_file)
    body = U.read(U.BODY)
    txt = 'import Goldbach\n\n' + body + '\n#l34_axscan\n'  # CHECK_HEADER without the five `import Goldbach.Pilot.*`
    U.write(lean_file, txt)
    env = dict(os.environ)
    env['PATH'] = os.path.dirname(LAKE) + os.pathsep + env.get('PATH', '')
    t0 = time.time()
    p = subprocess.run([LAKE, 'env', 'lean', lean_file], cwd=U.LEAN, capture_output=True, env=env, timeout=1800)
    secs = round(time.time() - t0, 1)
    so = p.stdout.decode('utf-8', errors='replace').replace('\r', '')
    se = p.stderr.decode('utf-8', errors='replace').replace('\r', '')
    U.write(os.path.join(big, 'nopilot_check.out'), so)
    U.write(os.path.join(big, 'nopilot_check.err'), se)
    r = U.parse_l34(so)
    ok_need = U.axscan_ok(r, need_pilot=True)
    ok_noneed = U.axscan_ok(r, need_pilot=False)
    ctrl = U.parse_l34(U.read(DRY_PILOT_OUT))
    R = {'input': lean_file.replace('\\', '/'), 'input_sha256': sha_b(txt.encode('utf-8')),
         'header': 'import Goldbach (no Goldbach.Pilot.* imports)', 'body_sha256': U.sha_file(U.BODY),
         'lean_exit': p.returncode, 'seconds': secs, 'stderr_bytes': len(se), 'errors': U.count_errors(so),
         'axscan_line': [l for l in so.splitlines() if l.startswith('L34_AXSCAN')],
         'axscan': r['axscan'], 'axscan_ok_need_pilot': ok_need, 'axscan_ok_without_pilot_requirement': ok_noneed,
         'expected': False,
         'ok': (p.returncode == 0 and r['axscan'] is not None and r['axscan'].get('pilot') == 0 and ok_need is False
                and ok_noneed is True),
         'control_attempt2_dry_pilot': {'file': DRY_PILOT_OUT, 'sha256': U.sha_file(DRY_PILOT_OUT),
                                        'axscan': ctrl['axscan'], 'axscan_ok_need_pilot': U.axscan_ok(ctrl, need_pilot=True),
                                        'expected': True}}
    R['control_ok'] = R['control_attempt2_dry_pilot']['axscan_ok_need_pilot'] is True
    R['all_ok'] = R['ok'] and R['control_ok']
    U.wjson(out, R)
    log(res, 'pilot exit=%s secs=%s axscan=%s ok_need=%s ok=%s control=%s' % (p.returncode, secs, r['axscan'], ok_need,
                                                                              R['ok'], R['control_ok']))
    progress('pilot bitti', 'calisiyor')


# ------------------------------------------------------------------ run.sh guards
def snapshot(big, tag):
    """listing (rel, size, mtime_ns, sha256) of every file under BUILD_DIR; full list in results_big."""
    t0 = time.time()
    rows = []
    for dp, dn, fn in os.walk(BUILD_DIR):
        dn.sort()
        for f in sorted(fn):
            q = os.path.join(dp, f)
            st = os.stat(q)
            rows.append('%s %d %d %s' % (U.sha_file(q), st.st_size, st.st_mtime_ns,
                                         os.path.relpath(q, BUILD_DIR).replace(os.sep, '/')))
    rows.sort(key=lambda s: s.split(' ', 3)[3])
    txt = '\n'.join(rows) + '\n'
    lp = os.path.join(big, 'build_snapshot_%s.txt' % tag)
    no_overwrite(lp)
    U.write(lp, txt)
    shaonly = '\n'.join('%s %s' % (r.split(' ', 3)[0], r.split(' ', 3)[3]) for r in rows) + '\n'
    st = os.stat(BUILD_DIR)
    return {'tag': tag, 'time': now(), 'build_dir': BUILD_DIR, 'exists': os.path.isdir(BUILD_DIR),
            'dir_mtime_ns': st.st_mtime_ns, 'dir_ctime_ns': st.st_ctime_ns,
            'lean_dotlake_realpath': os.path.realpath(os.path.join(U.LEAN, '.lake')).replace('\\', '/'),
            'n_files': len(rows), 'total_bytes': sum(int(r.split(' ', 3)[1]) for r in rows),
            'listing_file': lp.replace('\\', '/'), 'listing_sha256': sha_b(txt.encode('utf-8')),
            'sha_name_list_sha256': sha_b(shaonly.encode('utf-8')), 'seconds': round(time.time() - t0, 1)}


def run_sh(res, big, run, tag):
    """bash code/scripts/faz5_L34_run.sh --run <run> --phase build; stdout/stderr to results_big files (no pipe wait)."""
    rel = os.path.relpath(run, ROOT).replace('\\', '/')
    so_p, se_p = os.path.join(big, 'runsh_%s.out' % tag), os.path.join(big, 'runsh_%s.err' % tag)
    no_overwrite(so_p)
    cmd = [BASH, 'code/scripts/faz5_L34_run.sh', '--run', rel, '--phase', 'build']
    log(res, 'call %s: (cd %s && bash code/scripts/faz5_L34_run.sh --run %s --phase build)' % (tag, ROOT, rel))
    t0 = time.time()
    with open(so_p, 'wb') as so, open(se_p, 'wb') as se:
        p = subprocess.run(cmd, cwd=ROOT, stdout=so, stderr=se, timeout=600)
    secs = round(time.time() - t0, 1)
    o = U.read(so_p).replace('\r', '')
    e = U.read(se_p).replace('\r', '')
    log(res, 'call %s exit=%s secs=%s stdout=%r stderr_bytes=%d' % (tag, p.returncode, secs, o.strip()[-300:], len(e)))
    return {'command': 'bash code/scripts/faz5_L34_run.sh --run %s --phase build' % rel, 'cwd': ROOT, 'exit': p.returncode,
            'seconds': secs, 'stdout': o.strip()[-600:], 'stderr': e.strip()[-600:]}


def folder_state(run):
    big_run = '<data>/results_big/' + os.path.relpath(run, ROOT + '/results').replace('\\', '/')
    files = sorted(os.listdir(run)) if os.path.isdir(run) else []
    st = {'files': files, 'FAILED.txt': U.read(os.path.join(run, 'FAILED.txt'), '') if 'FAILED.txt' in files else None,
          'phase_started_build.txt': U.read(os.path.join(run, 'phase_started_build.txt'), '').strip() or None,
          'log_tail': U.read(os.path.join(run, 'log.txt'), '').strip().splitlines()[-5:] if 'log.txt' in files else [],
          'big_run': big_run, 'big_old_build_present': os.path.exists(os.path.join(big_run, 'old_build')),
          'big_files': sorted(os.listdir(big_run)) if os.path.isdir(big_run) else []}
    st['build_not_started'] = not any(f in files for f in ('moved_build.txt', 'build_order.txt', 'calls.txt', 'env.txt',
                                                             'cache_state.txt', 'build_seconds.txt')) \
        and not st['big_old_build_present']
    return st


def same_build(a, b):
    keys = ('exists', 'n_files', 'total_bytes', 'listing_sha256', 'sha_name_list_sha256', 'dir_mtime_ns',
            'lean_dotlake_realpath')
    return all(a[k] == b[k] for k in keys)


def cmd_guards(res, big):
    out = os.path.join(res, 'guards.json')
    no_overwrite(out)
    progress('guards', 'calisiyor')
    prog_before = U.read(PROGRESS_PREP2, '')
    U.write(os.path.join(res, 'progress_L34_prep2_before.txt'), prog_before)
    run_i = os.path.join(res, 'run_noprereg').replace('\\', '/')
    run_ii = os.path.join(res, 'run_badsha').replace('\\', '/')
    for r in (run_i, run_ii):
        no_overwrite(r)
    R = {'snapshots': []}
    s0 = snapshot(big, '0_before')
    R['snapshots'].append(s0)
    # (i) prereg missing
    st_pre = {'folder_exists_before': os.path.exists(run_i)}
    c1 = run_sh(res, big, run_i, 'i_noprereg')
    s1 = snapshot(big, '1_after_i')
    R['snapshots'].append(s1)
    f1 = folder_state(run_i)
    R['i_prereg_missing'] = dict(c1, pre=st_pre, folder=f1, build_unchanged=same_build(s0, s1), expected_exit=4,
                                 ok=(c1['exit'] == 4 and f1['FAILED.txt'] is not None
                                     and 'early exit: prereg.md / prereg_sha256.txt missing' in f1['FAILED.txt']
                                     and f1['build_not_started'] and same_build(s0, s1)))
    # (ii) prereg present, recorded sha wrong
    os.makedirs(run_ii)
    U.write(os.path.join(run_ii, 'prereg.md'), 'synthetic prereg (guardtest; recorded sha deliberately wrong)\n')
    wrong = '0' * 64
    U.write(os.path.join(run_ii, 'prereg_sha256.txt'), wrong + '\n')
    pok, pinfo = U.prereg_check(run_ii)  # safety: the frozen check must reject the folder BEFORE run.sh is called
    if pok:
        U.wjson(out, dict(R, aborted='prereg_check accepted the wrong-sha folder; run.sh NOT called'))
        raise SystemExit('ABORT: prereg_check accepted the wrong-sha folder; run.sh not called')
    c2 = run_sh(res, big, run_ii, 'ii_badsha')
    s2 = snapshot(big, '2_after_ii')
    R['snapshots'].append(s2)
    f2 = folder_state(run_ii)
    R['ii_prereg_sha_wrong'] = dict(c2, pre={'prereg_check_ok': pok, 'prereg_check': pinfo, 'recorded_sha': wrong},
                                    folder=f2, build_unchanged=same_build(s1, s2), expected_exit=4,
                                    ok=(c2['exit'] == 4 and f2['FAILED.txt'] is not None
                                        and 'early exit: prereg check' in f2['FAILED.txt']
                                        and not any(x.startswith('verify_') for x in f2['files'])
                                        and f2['build_not_started'] and same_build(s1, s2)))
    # (iii) same phase again in the folder of (i)
    failed_before = f1['FAILED.txt']
    started_before = f1['phase_started_build.txt']
    c3 = run_sh(res, big, run_i, 'iii_repeat')
    s3 = snapshot(big, '3_after_iii')
    R['snapshots'].append(s3)
    f3 = folder_state(run_i)
    R['iii_same_phase_repeat'] = dict(c3, folder=f3, build_unchanged=same_build(s2, s3), expected_exit=2,
                                      failed_unchanged=f3['FAILED.txt'] == failed_before,
                                      phase_started_unchanged=f3['phase_started_build.txt'] == started_before,
                                      ok=(c3['exit'] == 2 and 'already started' in c3['stdout']
                                          and f3['FAILED.txt'] == failed_before
                                          and f3['phase_started_build.txt'] == started_before
                                          and f3['build_not_started'] and same_build(s2, s3)))
    R['build_unchanged_all'] = same_build(s0, s3) and all(same_build(s0, s) for s in R['snapshots'])
    R['all_ok'] = all(R[k]['ok'] for k in ('i_prereg_missing', 'ii_prereg_sha_wrong', 'iii_same_phase_repeat')) \
        and R['build_unchanged_all']
    prog_after = U.read(PROGRESS_PREP2, '')
    R['progress_L34_prep2'] = {'sha_before': sha_b(prog_before.encode('utf-8')), 'sha_after_calls': sha_b(prog_after.encode('utf-8')),
                               'note': 'run.sh derives results/_progress/L34_prep2.txt from the guard folder path; the '
                                       'content before the calls is kept in progress_L34_prep2_before.txt and restored'}
    U.write(os.path.join(res, 'progress_L34_prep2_during_guards.txt'), prog_after)
    U.write(PROGRESS_PREP2, prog_before.rstrip('\n') + '\nnot (%s): L34 guardtest run.sh cagrilari bu dosyayi gecici olarak '
            'uzerine yazdi; onceki icerik geri yuklendi (kopya: results/L34_prep2/20261201-160840/guardtest/'
            'progress_L34_prep2_before.txt)\n' % now())
    U.wjson(out, R)
    log(res, 'guards ' + json.dumps({k: R[k]['ok'] for k in ('i_prereg_missing', 'ii_prereg_sha_wrong',
                                                              'iii_same_phase_repeat')}) +
        ' build_unchanged_all=%s all_ok=%s' % (R['build_unchanged_all'], R['all_ok']))
    progress('guards bitti', 'calisiyor')


# ------------------------------------------------------------------ report
def cmd_report(res):
    out = os.path.join(res, 'result.txt')
    no_overwrite(out)
    b = U.rjson(os.path.join(res, 'btests.json')) or {}
    pl = U.rjson(os.path.join(res, 'pilot.json')) or {}
    g = U.rjson(os.path.join(res, 'guards.json')) or {}
    L = ['L34 ek kuru sinama (guardtest) -- definitions.md Surum 1.5g (O3); critic 20261201-1900 bolum 2',
         'arac: code/scripts/L34_guardtest_util.py sha256 %s' % U.sha_file(os.path.join(HERE, 'L34_guardtest_util.py')),
         'donmus betikler degistirilmedi: scripts_freeze %s, verify asagida' % U.sha_file(U.SCRIPTS_FREEZE),
         'rapor zamani: ' + now(), '', '== (b) sentetik agaclar (faz5_L34_util.b_source_tree, degistirilmeden)']
    for k in ('b_control_unchanged_copy', 'b_control_real_tree_with_freeze', 'b_statement_extra_literal',
              'b_theoremA_non_alias_line', 'b_compose_alias_deleted'):
        v = b.get(k, {})
        L.append('%-36s beklenen b_ok=%s gozlenen b_ok=%s set_ok=%s failed_files=%s -> %s' % (
            k, v.get('expected'), v.get('b_ok'), v.get('set_ok'), v.get('failed_files'), 'GECTI' if v.get('ok') else 'KALDI'))
        if v.get('mutation'):
            L.append('    mutasyon: %s' % v['mutation'])
            L.append('    dosya kurali: %s ok=%s ayrinti=%s' % (v.get('file_rule'), v.get('file_ok'),
                                                            json.dumps(v.get('file_detail'), ensure_ascii=False)))
    L += ['', '== def listesi esitligi (faz5_L34_util.def_names_in / cmd_mkcheck real, ROOT sentetik kopya; olcut parcasi '
          'metrics_check:1247-1248)']
    for k in ('deflist_control_unchanged_copy', 'deflist_extra_def_statement', 'deflist_extra_def_hypotheses'):
        v = b.get(k, {})
        L.append('%-36s beklenen=%s gozlenen=%s def_lists=%s -> %s' % (
            k, v.get('expected'), v.get('criterion_part'), json.dumps(v.get('def_lists'), ensure_ascii=False),
            'GECTI' if v.get('ok') else 'KALDI'))
    L += ['', '== pilot > 0 (faz5_L34_util.parse_l34 + axscan_ok(need_pilot=True))',
          'Pilot import etmeyen girdi: lean exit=%s sure=%ss %s -> axscan_ok=%s (beklenen False); pilot sarti olmadan=%s -> %s' % (
              pl.get('lean_exit'), pl.get('seconds'), pl.get('axscan_line'), pl.get('axscan_ok_need_pilot'),
              pl.get('axscan_ok_without_pilot_requirement'), 'GECTI' if pl.get('ok') else 'KALDI'),
          'kontrol (attempt2 dry_pilot.out): axscan=%s axscan_ok=%s (beklenen True) -> %s' % (
              (pl.get('control_attempt2_dry_pilot') or {}).get('axscan'),
              (pl.get('control_attempt2_dry_pilot') or {}).get('axscan_ok_need_pilot'),
              'GECTI' if pl.get('control_ok') else 'KALDI'),
          '', '== run.sh korumalari (bash code/scripts/faz5_L34_run.sh --run <guard> --phase build)']
    for k in ('i_prereg_missing', 'ii_prereg_sha_wrong', 'iii_same_phase_repeat'):
        v = g.get(k, {})
        f = v.get('folder', {})
        L.append('%-24s komut: %s' % (k, v.get('command')))
        L.append('    exit=%s (beklenen %s); stdout=%r' % (v.get('exit'), v.get('expected_exit'), v.get('stdout')))
        L.append('    FAILED.txt=%r' % f.get('FAILED.txt'))
        L.append('    klasor dosyalari=%s; build basladi mi=%s; old_build=%s; .lake/build degismedi=%s -> %s' % (
            f.get('files'), not f.get('build_not_started'), f.get('big_old_build_present'), v.get('build_unchanged'),
            'GECTI' if v.get('ok') else 'KALDI'))
    L.append('')
    L.append('.lake/build anlik goruntuleri (her cagridan once ve sonra; dosya listesi + boyut + mtime + sha256):')
    for s in g.get('snapshots', []):
        L.append('  %-12s %s exists=%s n_files=%s bytes=%s listing_sha256=%s sha_name_list_sha256=%s dir_mtime_ns=%s '
                 'realpath=%s' % (s['tag'], s['time'], s['exists'], s['n_files'], s['total_bytes'], s['listing_sha256'],
                                  s['sha_name_list_sha256'], s['dir_mtime_ns'], s['lean_dotlake_realpath']))
    L.append('build_unchanged_all=%s' % g.get('build_unchanged_all'))
    allok = bool(b.get('all_ok') and pl.get('all_ok') and g.get('all_ok'))
    L += ['', 'SONUC: btests=%s pilot=%s guards=%s => HEPSI BEKLENDIGI GIBI: %s' % (b.get('all_ok'), pl.get('all_ok'),
                                                                                g.get('all_ok'), allok)]
    U.write(out, '\n'.join(L) + '\n')
    s = U.sha_file(out)
    U.write(os.path.join(res, 'result_sha256.txt'), s + '\n')
    U.wjson(os.path.join(res, 'result.json'), {'btests_all_ok': b.get('all_ok'), 'pilot_all_ok': pl.get('all_ok'),
                                               'guards_all_ok': g.get('all_ok'), 'all_ok': allok,
                                               'result_txt_sha256': s})
    log(res, 'report all_ok=%s result.txt sha256 %s' % (allok, s))
    progress('bitti', 'bitti (all_ok=%s)' % allok)


def main():
    a = sys.argv[1:]
    if not a:
        raise SystemExit(__doc__)
    c = a[0]
    if c == 'init':
        cmd_init(a[1], a[2])
    elif c == 'btests':
        cmd_btests(a[1], a[2])
    elif c == 'pilot':
        cmd_pilot(a[1], a[2])
    elif c == 'guards':
        cmd_guards(a[1], a[2])
    elif c == 'report':
        cmd_report(a[1])
    else:
        raise SystemExit('unknown subcommand ' + c)


if __name__ == '__main__':
    main()
