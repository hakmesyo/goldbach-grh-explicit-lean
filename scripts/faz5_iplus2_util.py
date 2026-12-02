"""faz5_iplus2 ((i+) Lean Asama 2, C_A = 311/100) helpers and pre-registered criteria.

Pre-registration: results/faz5_iplus2/<run>/prereg.md (written BEFORE this script; its sha256 is PREREG_SHA below).
Python: <data>/venv/Scripts/python.exe -B code/scripts/faz5_iplus2_util.py <subcommand> ...

Subcommands
  topo <out_list>                      build list: reverse-import closure of the 12 changed modules intersected with the
                                       import closure of the root `Goldbach`, dependencies first (one module per line)
  snapshot <run> <base_dir>            (before any edit) copies of the 12 files -> <base_dir>; source-tree sha list ->
                                       <run>/base_sources_sha256.txt; comparison with the Asama 1 end list
  frozenbox <out_path>                 frozen v8.1 BoxLemmaU.lean (read from the archive, archive unchanged) -> out_path
  mkcheck <mode> <out_lean>            check file = header + code/scripts/iplus2_check_body.lean + invocations
                                       (mode: real | dry_clean | dry_sorry | dry_axiom)
  mkneg <outdir>                       negative-test files P, N1, N2 (method of m8c_util.py mkneg)
  drytok <out_json>                    dry tests of d'(i) and of the metric functions (python only)
  drylean <dry_dir> <tok_json> <out_txt> <out_json>   dry tests of d'(ii) from the Lean outputs; summary
  metrics --run R --out O --big B      criteria (a)-(j) -> R/metrics.json; FAILED.txt if any is false
"""
import argparse
import difflib
import hashlib
import json
import os
import re
import shutil
import sys
import tarfile
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from statement_hash import lean_rule, normalise  # noqa: E402  (rule R1-R5, unchanged)
from m8c_util import split_imports  # noqa: E402  (mkneg method, unchanged)

ROOT = os.path.abspath(os.path.join(HERE, '..', '..')).replace('\\', '/')
LEAN = ROOT + '/code/lean'
PREREG_SHA = '02da21f24e1477041ee76c7317d8fb36c137b39cec49ae2807ea08ded32d3919'
A1_RUN = ROOT + '/results/faz5_iplus/20261130-235318'
FREEZE_MANIFEST = ROOT + '/results/freeze_lean_v8_1/20261130-172855/sources_sha256.txt'
TAR = '<data>/frozen/lean_v8_1/lean_v8_1_src_20261130-172855.tar.gz'
BODY = HERE + '/iplus2_check_body.lean'
STD = {'propext', 'Classical.choice', 'Quot.sound'}

K_FILES = ['code/lean/Goldbach/TheoremA.lean', 'code/lean/Goldbach/Statement.lean', 'code/lean/Goldbach/Final.lean',
           'code/lean/Goldbach/Elementary/Chebyshev.lean', 'code/lean/Goldbach/Cert/Compose.lean']
Y_FILES = ['code/lean/Goldbach/Basic.lean', 'code/lean/Goldbach/Cert/Close2c.lean', 'code/lean/Goldbach/Cert/Close2d.lean',
           'code/lean/Goldbach/Analytic/Montage.lean', 'code/lean/Goldbach/Cert/Const44Axioms.lean',
           'code/lean/Goldbach/Cert/Close2cBasic.lean', 'code/lean/Goldbach/Analytic/LemmaUAnalytic.lean']
CHANGED = sorted(K_FILES + Y_FILES)
LIT_RULE = {'code/lean/Goldbach/Statement.lean': 2, 'code/lean/Goldbach/Final.lean': 2,
            'code/lean/Goldbach/Elementary/Chebyshev.lean': 3}
OLD_LIT, NEW_LIT = '22 / 5', '311 / 100'


def mod_of(rel):
    return rel[len('code/lean/'):-5].replace('/', '.')


CHANGED_MODS = [mod_of(p) for p in CHANGED]

# (e) names
E_NAMES = [
    'Goldbach.Final.final_theoremA', 'Goldbach.Final.final_corollaryC', 'StatementBridge.mainTheorem_holds',
    'StatementBridge.corollary_holds', 'Goldbach.Cert.Sharp.C_le_C_A', 'Goldbach.Cert.Sharp.C_le_C_I',
    'Goldbach.Analytic.lemmaU_main',
    'Goldbach.Cert.Box.LSlo_le', 'Goldbach.Cert.Box.bAz_sub_cstar_neg', 'Goldbach.Cert.Box.betaT1_neg',
    'Goldbach.Cert.Box.log_e1_cbar_t1_le', 'Goldbach.Cert.Box.ElowU_le', 'Goldbach.Cert.Box.EhighU_le',
    'Goldbach.Cert.Box.gZI_le', 'Goldbach.Cert.Box.gD_le', 'Goldbach.Cert.Box.a0I_segment_le',
    'Goldbach.Cert.Box.a0I_curve_le', 'Goldbach.Cert.Box.A0I_le_A0',
    'Goldbach.Cert.Sharp.enc_a0Val_I', "Goldbach.Cert.Sharp.enc_a0Val_I'", 'Goldbach.Cert.Sharp.enc_s_I',
    'Goldbach.Cert.Sharp.enc_Kp_I', 'Goldbach.Cert.Sharp.C_formula_bounds_le_I', 'Goldbach.Cert.Sharp.enc_a0Val',
    'Goldbach.Cert.Sharp.a0Val_eq_def', 'Goldbach.Analytic.Zhat_le_splitS', 'Goldbach.Analytic.LowOrder.Splus_bound',
    'Goldbach.TheoremA_used', 'Goldbach.CorollaryC_used', 'Goldbach.Analytic.LowOrder.theoremA_used_holds',
    'Goldbach.Analytic.LowOrder.corollaryC_used_holds', 'Goldbach.Elementary.theoremA_used_of_propKstar',
    'Goldbach.Cert.Estar.propKstar_numeric', 'Goldbach.Cert.Estar.propKstar_numeric_full',
    'Goldbach.Cert.Sharp.C_le_C_A_of_step2b', 'Goldbach.theoremA_final_iff', 'Goldbach.theoremA_used_iff',
    'Goldbach.C_A6sharp_le_C_A', 'Goldbach.C_A6sharp_coarse_le_C_A', 'Goldbach.C_A_sub_A6sharp_coarse',
    'Goldbach.C_A_le_C_A_v11', 'Goldbach.C_A_le_C_A_v13',
]
# (f) types / values
T_NAMES = ['Goldbach.Final.final_theoremA', 'Goldbach.Final.final_corollaryC',
           'Goldbach.Analytic.LowOrder.theoremA_used_holds', 'Goldbach.Analytic.LowOrder.corollaryC_used_holds',
           'StatementBridge.mainTheorem_holds', 'StatementBridge.corollary_holds',
           'Goldbach.Analytic.LowOrder.Splus_bound', 'Goldbach.Analytic.lemmaU_main',
           'Goldbach.Cert.Sharp.C_le_C_A', 'Goldbach.Cert.Sharp.C_le_C_I']
V_NAMES = ['Goldbach.TheoremA_used', 'Goldbach.CorollaryC_used', 'Goldbach.TheoremA_final', 'Goldbach.CorollaryC_final',
           'Statement.mainTheorem', 'Statement.corollary', 'Goldbach.C_A']
LIT_ENTRIES = ['T:Goldbach.Final.final_theoremA', 'T:Goldbach.Final.final_corollaryC'] + ['V:' + n for n in V_NAMES]


def sha(b):
    return hashlib.sha256(b).hexdigest()


def sha_file(p):
    with open(p, 'rb') as f:
        return sha(f.read())


def read(p):
    with open(p, encoding='utf-8', errors='replace') as f:
        return f.read()


def write(p, s):
    os.makedirs(os.path.dirname(os.path.abspath(p)), exist_ok=True)
    with open(p, 'w', encoding='utf-8', newline='\n') as f:
        f.write(s)


def hashes(p):
    d = {}
    for line in read(p).splitlines():
        m = re.match(r'^([0-9a-f]{64})\s+\*?(.+?)\s*$', line)
        if m:
            d[m.group(2)] = m.group(1)
    return d


# ------------------------------------------------------------------ lexical scanner (comments, strings)
def classify(t):
    """Per-character class: 'c' code, 'm' comment, 's' string literal; newlines inside comments stay '\n' with class 'm'.
    Lean rules: nested block comments /- -/ (incl. /-- and /-!), line comments -- outside block comments, string
    literals "..." with backslash escapes outside comments."""
    cls = []
    i, n, depth = 0, len(t), 0
    while i < n:
        if depth > 0:
            if t.startswith('/-', i):
                depth += 1
                cls += ['m', 'm']
                i += 2
            elif t.startswith('-/', i):
                depth -= 1
                cls += ['m', 'm']
                i += 2
            else:
                cls.append('m')
                i += 1
            continue
        if t.startswith('--', i):
            j = t.find('\n', i)
            j = n if j < 0 else j
            cls += ['m'] * (j - i)
            i = j
            continue
        if t.startswith('/-', i):
            depth = 1
            cls += ['m', 'm']
            i += 2
            continue
        if t[i] == '"':
            cls.append('s')
            i += 1
            closed = False
            while i < n:
                if t[i] == '\\' and i + 1 < n:
                    cls += ['s', 's']
                    i += 2
                    continue
                cls.append('s')
                if t[i] == '"':
                    i += 1
                    closed = True
                    break
                i += 1
            if not closed:
                raise ValueError('unterminated string literal')
            continue
        cls.append('c')
        i += 1
    if depth != 0:
        raise ValueError('unterminated block comment')
    return cls


def code_only(t):
    """Text with comments and string literals blanked (newlines kept) — for the d'(i) token scan."""
    cls = classify(t)
    return ''.join(ch if (k == 'c' or ch == '\n') else ' ' for ch, k in zip(t, cls))


def rule_Rprime(raw):
    """Rule R' = R1-R5 of statement_hash.py, with string literals kept as code (comment markers inside strings ignored)."""
    t = raw.replace('\r\n', '\n').replace('\r', '\n')
    cls = classify(t)
    keep = []
    for line_chars in _lines(t, cls):
        had_comment = any(k == 'm' for _, k in line_chars)
        l2 = ''.join(ch for ch, k in line_chars if k != 'm')
        if had_comment and l2.strip() == '':
            continue
        keep.append(l2)
    return normalise(keep)


def _lines(t, cls):
    cur = []
    for ch, k in zip(t, cls):
        if ch == '\n':
            yield cur
            cur = []
        else:
            cur.append((ch, k))
    yield cur


WORDS = ['sorry', 'admit', 'native_decide', 'implemented_by', 'extern']
AXIOM_DECL = re.compile(r'^\s*(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|unsafe|partial|nonrec|public)\s+)*axiom(?![A-Za-z0-9_\'!?])')


def is_id(c):
    return c.isalnum() or c in "_'!?"


def token_hits(text):
    code = code_only(text)
    hits = []
    for w in WORDS:
        for m in re.finditer(re.escape(w), code):
            a, b = m.start(), m.end()
            if (a > 0 and is_id(code[a - 1])) or (b < len(code) and is_id(code[b])):
                continue
            hits.append({'token': w, 'line': code.count('\n', 0, a) + 1})
    for i, l in enumerate(code.split('\n'), 1):
        if AXIOM_DECL.match(l):
            hits.append({'token': 'axiom-decl', 'line': i})
    return hits


def lean_files(lean_dir):
    out = [os.path.join(lean_dir, 'Goldbach.lean')]
    for dp, dn, fn in os.walk(os.path.join(lean_dir, 'Goldbach')):
        for f in fn:
            if f.endswith('.lean'):
                out.append(os.path.join(dp, f))
    return sorted(out)


def raw_hit(l):
    return 'sorry' in l or 'native_decide' in l or 'admit' in l or l.startswith('axiom ')


# ------------------------------------------------------------------ sources, import graph
def scan_sources(lean_dir):
    out = {}
    for dp, dn, fn in os.walk(lean_dir):
        dn[:] = [d for d in dn if d != '.lake']
        for f in fn:
            if f.endswith('.lean') or f.startswith('lakefile') or f in ('lean-toolchain', 'lake-manifest.json'):
                p = os.path.join(dp, f)
                rel = 'code/lean/' + os.path.relpath(p, lean_dir).replace(os.sep, '/')
                out[rel] = sha_file(p)
    return out


def import_graph(lean_dir):
    g = {}
    for dp, dn, fn in os.walk(lean_dir):
        dn[:] = [d for d in dn if d != '.lake']
        for f in fn:
            if f.endswith('.lean'):
                p = os.path.join(dp, f)
                mod = os.path.relpath(p, lean_dir)[:-5].replace(os.sep, '.')
                g[mod] = re.findall(r'^import\s+(\S+)', read(p), re.M)
    return g


def rev_closure(g, seeds):
    rev = {}
    for m, imps in g.items():
        for i in imps:
            rev.setdefault(i, set()).add(m)
    seen, stack = set(seeds), list(seeds)
    while stack:
        x = stack.pop()
        for y in rev.get(x, ()):
            if y not in seen:
                seen.add(y)
                stack.append(y)
    return seen


def fwd_closure(g, root):
    seen, stack = {root}, [root]
    while stack:
        x = stack.pop()
        for y in g.get(x, ()):
            if y in g and y not in seen:
                seen.add(y)
                stack.append(y)
    return seen


def build_list(lean_dir):
    g = import_graph(lean_dir)
    clos = rev_closure(g, CHANGED_MODS) & fwd_closure(g, 'Goldbach')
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
    return order


# ------------------------------------------------------------------ check-file outputs
def parse_check(text):
    types, vals, axs, axdecl, audit = {}, {}, {}, [], None
    for line in text.splitlines():
        p = line.split('\t')
        if p[0] == 'IP2_TYPE' and len(p) >= 3:
            types[p[1]] = None if p[2] == 'MISSING' else (p[2], p[3] if len(p) > 3 else '')
        elif p[0] == 'IP2_VALUE' and len(p) >= 3:
            vals[p[1]] = None if p[2] in ('MISSING', 'NOVALUE') else p[2]
        elif p[0] == 'IP2_AXIOMS' and len(p) >= 3:
            axs[p[1]] = None if p[2] == 'MISSING' else [a.strip() for a in p[2].strip('[]').split(',') if a.strip()]
        elif p[0] == 'IP2_AXIOMDECL':
            axdecl.append(p[1:])
        elif p[0] == 'IP2_AUDIT' and len(p) >= 3:
            audit = (int(p[1]), int(p[2]))
    return types, vals, axs, axdecl, audit


def d2_eval(text, names):
    _, _, axs, axdecl, audit = parse_check(text)
    det = {n: axs.get(n, None) for n in names}
    ok = audit is not None and audit[1] == 0 and not axdecl and all(
        det[n] is not None and set(det[n]) <= STD for n in names)
    return bool(ok), {'audit': audit, 'axiom_decls': axdecl, 'axioms': det}


def lit_compare(base, new, expect_lit):
    """(f) rule: new == base with OLD_LIT -> NEW_LIT; if expect_lit: exactly one occurrence each side."""
    if base is None or new is None:
        return False
    if new != base.replace(OLD_LIT, NEW_LIT):
        return False
    if expect_lit:
        return base.count(OLD_LIT) == 1 and new.count(NEW_LIT) == 1 and OLD_LIT not in new
    return OLD_LIT not in base and new == base


# ------------------------------------------------------------------ subcommands
def cmd_topo(out_list):
    lst = build_list(LEAN)
    write(out_list, '\n'.join(lst) + '\n')
    print('IP2_TOPO %d modules' % len(lst))


def cmd_snapshot(run, base_dir):
    cur = scan_sources(LEAN)
    lines = ['%s *%s' % (cur[p], p) for p in sorted(cur)]
    write(os.path.join(run, 'base_sources_sha256.txt'), '\n'.join(lines) + '\n')
    for p in CHANGED:
        dst = os.path.join(base_dir, p)
        os.makedirs(os.path.dirname(dst), exist_ok=True)
        shutil.copyfile(os.path.join(ROOT, p), dst)
    a1 = hashes(os.path.join(A1_RUN, 'sources_sha256_end.txt'))
    a1l = {p: h for p, h in a1.items() if p.startswith('code/lean/')}
    same = a1l == cur
    res = {'n_sources': len(cur), 'equal_to_asama1_end': same,
           'diff_vs_asama1_end': sorted(p for p in set(a1l) | set(cur) if a1l.get(p) != cur.get(p)),
           'base_copies_sha256': {p: sha_file(os.path.join(base_dir, p)) for p in CHANGED}}
    write(os.path.join(run, 'base_check.json'), json.dumps(res, indent=1))
    print('IP2_SNAPSHOT', json.dumps({'n': len(cur), 'equal_to_asama1_end': same}))


def cmd_frozenbox(out_path):
    man = hashes(FREEZE_MANIFEST)
    with tarfile.open(TAR, 'r:gz') as tf:
        b = tf.extractfile('code/lean/Goldbach/Cert/BoxLemmaU.lean').read()
    assert sha(b) == man['code/lean/Goldbach/Cert/BoxLemmaU.lean']
    os.makedirs(os.path.dirname(os.path.abspath(out_path)), exist_ok=True)
    with open(out_path, 'wb') as f:
        f.write(b)
    print('IP2_FROZENBOX', sha(b))


def cmd_mkcheck(mode, out_lean):
    body = read(BODY)
    if mode == 'real':
        txt = 'import Goldbach\n\n' + body + '\n'
        txt += '#ip2_type ' + ' '.join(T_NAMES) + '\n\n'
        txt += '#ip2_value ' + ' '.join(V_NAMES) + '\n\n'
        txt += '#ip2_axioms ' + ' '.join(E_NAMES) + '\n\n'
        txt += '#ip2_audit\n'
    elif mode == 'dry_clean':
        txt = 'import Mathlib\n\n' + body + '\n'
        txt += 'theorem ip2_good : (1 : ℕ) = 1 := rfl\n\n#ip2_axioms ip2_good\n\n#ip2_audit\n'
    elif mode == 'dry_sorry':
        txt = 'import Mathlib\n\n' + body + '\n'
        txt += 'theorem ip2_good : (1 : ℕ) = 1 := rfl\n\n'
        txt += 'theorem ip2_bad_sorry : (1 : ℕ) = 2 := sorryAx ((1 : ℕ) = 2) false\n\n'
        txt += '#ip2_axioms ip2_good ip2_bad_sorry\n\n#ip2_audit\n'
    elif mode == 'dry_axiom':
        txt = 'import Mathlib\n\n' + body + '\n'
        txt += 'axiom ip2_bad_axiom : (1 : ℕ) = 2\n\ntheorem ip2_uses_ax : (1 : ℕ) = 2 := ip2_bad_axiom\n\n'
        txt += '#ip2_axioms ip2_uses_ax\n\n#ip2_audit\n'
    else:
        raise SystemExit('unknown mode')
    write(out_lean, txt)
    print('IP2_MKCHECK', mode, sha(txt.encode('utf-8')), 'body', sha_file(BODY))


def cmd_mkneg(outdir):
    s_body = split_imports(read(os.path.join(LEAN, 'Goldbach', 'Statement.lean')))
    b_body = split_imports(read(os.path.join(LEAN, 'Goldbach', 'StatementBridge.lean')))
    header = 'import Mathlib\nimport Goldbach.Final\n'
    variants = {'P': [], 'N1': [(NEW_LIT, '31 / 10')], 'N2': [('4 * 10 ^ 18', '4 * 10 ^ 17')]}
    info = {}
    for v, reps in variants.items():
        s = s_body
        counts = {}
        for a, b in reps:
            counts[a] = s.count(a)
            s = s.replace(a, b)
        text = header + s + '\n' + b_body
        info[v] = {'replacements': counts, 'bridge_first_line': len((header + s + '\n').splitlines()) + 1,
                   'n_lines': len(text.splitlines())}
        write(os.path.join(outdir, v + '.lean'), text)
    write(os.path.join(outdir, 'mkneg.json'), json.dumps(info, indent=1))
    print('IP2_MKNEG ' + json.dumps(info))


# ------------------------------------------------------------------ dry tests
def cmd_drytok(out_json):
    res = {}
    # d'(i): the four pre-registered cases (+ extras)
    cases = {
        'code_sorry': ('theorem t : 1 = 1 := by\n  sorry\n', False),
        'nested_comment_sorry': ('/- outer /- inner sorry -/ still comment sorry -/\ntheorem t : 1 = 1 := rfl\n', True),
        'string_sorry': ('def s : String := "sorry -- /- not a comment"\ntheorem t : 1 = 1 := rfl\n', True),
        'extra_docstring_sorry': ('/-- no `sorry` here -/\ntheorem t : 1 = 1 := rfl\n', True),
        'extra_axiom_decl': ('/-- doc -/ axiom foo : False\n', False),
        'extra_private_axiom': ('private axiom foo : False\n', False),
        'extra_native_decide': ('example : 2 + 2 = 4 := by native_decide\n', False),
        'extra_sorryAx_name_only': ('theorem t : (1 : Nat) = 2 := sorryAx _ false\n', True),
        'extra_line_comment_admit': ('theorem t : 1 = 1 := rfl -- admit\n', True),
        'extra_extern_attr': ('@[extern "c_fn"] opaque f : Nat → Nat\n', False),
        'extra_print_axioms': ('#print axioms foo\nopen Lean in\n#eval (ConstantInfo.axiomInfo)\n', True),
    }
    ok_all = True
    for k, (txt, expect) in cases.items():
        got = len(token_hits(txt)) == 0
        res['tok_' + k] = {'expected_pass': expect, 'got_pass': got, 'ok': got == expect}
        ok_all = ok_all and got == expect
    # R' rule: string with comment markers is code; comment-only change is invisible; code change is visible
    a = 'def s : String := "a -- b"\n/-- doc one -/\ntheorem t : 1 = 1 := rfl\n'
    b = 'def s : String := "a -- b"\n/-- doc two,\nlonger -/\ntheorem t : 1 = 1 := rfl\n'
    c = 'def s : String := "a -- c"\n/-- doc one -/\ntheorem t : 1 = 1 := rfl\n'
    r1 = rule_Rprime(a) == rule_Rprime(b)
    r2 = rule_Rprime(a) != rule_Rprime(c)
    st = open(os.path.join(LEAN, 'Goldbach', 'Statement.lean'), 'rb').read().decode('utf-8')
    r3 = rule_Rprime(st) == lean_rule(st)
    res['Rprime_comment_only_equal'] = r1
    res['Rprime_string_change_detected'] = r2
    res['Rprime_equals_R_on_Statement'] = r3
    ok_all = ok_all and r1 and r2 and r3
    # metric negatives
    neg = {}
    neg['f_extra_hypothesis'] = lit_compare('A → B ≤ 22 / 5', 'A → Z → B ≤ 311 / 100', True) is False
    neg['f_literal_ok'] = lit_compare('A → B ≤ 22 / 5', 'A → B ≤ 311 / 100', True) is True
    neg['f_other_literal'] = lit_compare('A → B ≤ 22 / 5', 'A → B ≤ 31 / 10', True) is False
    neg['f_no_literal_identical'] = lit_compare('Goldbach.TheoremA_used', 'Goldbach.TheoremA_used', False) is True
    neg['d2_text_sorryAx'] = d2_eval('IP2_AXIOMS\tx\t[propext, sorryAx]\nIP2_AUDIT\t10\t0\n', ['x'])[0] is False
    neg['d2_text_axiomdecl'] = d2_eval('IP2_AXIOMS\tx\t[propext]\nIP2_AXIOMDECL\tfoo\tGoldbach.X\nIP2_AUDIT\t10\t1\n',
                                       ['x'])[0] is False
    neg['d2_text_missing'] = d2_eval('IP2_AUDIT\t10\t0\n', ['x'])[0] is False
    neg['d2_text_clean'] = d2_eval('IP2_AXIOMS\tx\t[Classical.choice, Quot.sound, propext]\nIP2_AUDIT\t10\t0\n',
                                   ['x'])[0] is True
    neg['b_extra_changed_file'] = (sorted(CHANGED + ['code/lean/Goldbach/Hypotheses.lean']) != CHANGED)
    neg['c_error_line'] = count_error_lines('x\nerror: foo\n') == 1 and count_error_lines('Build completed successfully\n') == 0
    neg['c_sorry_backtick'] = (count_sorry_warnings('f.lean:7:8: warning: declaration uses `sorry`\n') == 1
                               and count_sorry_warnings("w: declaration uses 'sorry'\n") == 1
                               and count_sorry_warnings('Build completed successfully\n') == 0)
    res['metric_negatives'] = neg
    ok_all = ok_all and all(neg.values())
    # build list sanity: no module name with lowercase 'error'
    lst = build_list(LEAN)
    res['build_list_n'] = len(lst)
    res['build_list_has_error_in_name'] = any('error' in m for m in lst)
    ok_all = ok_all and not res['build_list_has_error_in_name']
    res['all_ok'] = ok_all
    write(out_json, json.dumps(res, indent=1, ensure_ascii=False))
    print('IP2_DRYTOK all_ok=%s' % ok_all)
    sys.exit(0 if ok_all else 1)


def cmd_drylean(dry_dir, tok_json, out_txt, out_json):
    tok = json.load(open(tok_json, encoding='utf-8'))
    exp = {'dry_clean': (True, ['ip2_good']), 'dry_sorry': (False, ['ip2_good', 'ip2_bad_sorry']),
           'dry_axiom': (False, ['ip2_uses_ax'])}
    res = {}
    ok = True
    for k, (e, names) in exp.items():
        o = os.path.join(dry_dir, k + '.out')
        text = read(o) if os.path.exists(o) else ''
        got, det = d2_eval(text, names)
        res[k] = {'expected_pass': e, 'got_pass': got, 'ok': got == e, 'detail': det}
        ok = ok and got == e
    allok = ok and tok['all_ok']
    out = {'d2_lean_dry': res, 'tok_and_metric_dry_all_ok': tok['all_ok'], 'all_ok': allok}
    write(out_json, json.dumps(out, indent=1, ensure_ascii=False))
    lines = ['faz5_iplus2 kuru sinama (prereg §4 d′, §5; Surum 1.5b)']
    for k in ['tok_code_sorry', 'tok_nested_comment_sorry', 'tok_string_sorry']:
        lines.append('%s: beklenen=%s, cikan=%s, ok=%s' % (k, tok[k]['expected_pass'], tok[k]['got_pass'], tok[k]['ok']))
    lines.append('d2_sorryAx (dry_sorry): beklenen=False, cikan=%s, ok=%s' % (res['dry_sorry']['got_pass'],
                                                                              res['dry_sorry']['ok']))
    lines.append('ek: dry_clean beklenen=True cikan=%s; dry_axiom beklenen=False cikan=%s' % (
        res['dry_clean']['got_pass'], res['dry_axiom']['got_pass']))
    lines.append('ek token durumlari: ' + ', '.join('%s=%s' % (k, v['ok']) for k, v in tok.items()
                                                    if k.startswith('tok_extra')))
    lines.append("R' kurali: " + ', '.join('%s=%s' % (k, tok[k]) for k in tok if k.startswith('Rprime')))
    lines.append('metrik negatifleri: ' + ', '.join('%s=%s' % (k, v) for k, v in tok['metric_negatives'].items()))
    lines.append('HEPSI: %s' % allok)
    write(out_txt, '\n'.join(lines) + '\n')
    print('IP2_DRYLEAN all_ok=%s' % allok)
    sys.exit(0 if allok else 1)


# ------------------------------------------------------------------ metrics
def count_error_lines(text):
    return sum(1 for l in text.splitlines() if 'error' in l)


def count_sorry_warnings(text):
    """prereg_addendum.md: both forms ("declaration uses 'sorry'" and the Lean 4.35 form with backticks)."""
    return text.count("declaration uses 'sorry'") + text.count('declaration uses `sorry`')


def calls_of(run):
    c = {}
    p = os.path.join(run, 'calls.txt')
    if os.path.exists(p):
        for line in read(p).splitlines():
            t = line.split()
            if len(t) >= 4:
                c[t[0]] = {'exit': int(t[1]), 'seconds': int(t[2]), 'stderr_bytes': int(t[3])}
    return c


def extract_block(text):
    lines = text.split('\n')
    s = [i for i, l in enumerate(lines) if l.startswith('/-! ## (i+) (definitions.md Sürüm 1.5/1.5a)')]
    e = [i for i, l in enumerate(lines) if l == '  exact h.trans C_formula_bounds_le_I']
    if len(s) != 1 or len(e) != 1 or e[0] < s[0]:
        return None
    return '\n'.join(lines[s[0]:e[0] + 1]) + '\n'


def cmd_metrics(a):
    run, out, big = a.run, a.out, a.big
    M = {'seed': a.seed, 'experiment': 'faz5_iplus2'}
    crit = {}
    calls = calls_of(run)
    M['calls'] = calls

    # (a) prereg and ALL addenda
    pre = {}
    ok = True
    names = sorted(f[:-3] for f in os.listdir(run) if f.startswith('prereg') and f.endswith('.md'))
    for nm in names:
        p = os.path.join(run, nm + '.md')
        q = os.path.join(run, nm + '_sha256.txt')
        raw = open(p, 'rb').read()
        h = sha(raw)
        rec = read(q).split()[0] if os.path.exists(q) and read(q).split() else ''
        pre[nm] = {'sha256': h, 'recorded': rec, 'match': h == rec, 'has_CR': b'\r' in raw}
        ok = ok and h == rec and b'\r' not in raw
    ok = ok and 'prereg' in pre and pre['prereg']['sha256'] == PREREG_SHA
    M['prereg'] = pre
    crit['a_prereg'] = bool(ok)

    # (b) sources
    base = hashes(os.path.join(run, 'base_sources_sha256.txt'))
    cur = scan_sources(LEAN)
    changed = sorted(p for p in cur if p in base and cur[p] != base[p])
    added = sorted(p for p in cur if p not in base)
    removed = sorted(p for p in base if p not in cur)
    base_dir = os.path.join(big, 'base')
    co, lit = {}, {}
    for p in Y_FILES:
        o = read(os.path.join(base_dir, p))
        n = read(os.path.join(ROOT, p))
        ro, rn = rule_Rprime(o), rule_Rprime(n)
        co[p] = {'stripped_equal': ro == rn, 'old_stripped_sha256': sha(ro.encode()), 'new_stripped_sha256': sha(rn.encode()),
                 'full_changed': sha_file(os.path.join(base_dir, p)) != cur.get(p)}
    for p, k in LIT_RULE.items():
        o = read(os.path.join(base_dir, p))
        n = read(os.path.join(ROOT, p))
        ro, rn = rule_Rprime(o), rule_Rprime(n)
        lit[p] = {'old_count': ro.count(OLD_LIT), 'expected_count': k, 'new_count_new_lit': rn.count(NEW_LIT),
                  'new_has_old_lit': OLD_LIT in rn,
                  'rule_ok': ro.count(OLD_LIT) == k and rn == ro.replace(OLD_LIT, NEW_LIT)}
    sA = hashes(os.path.join(run, 'sources_sha256_start_A.txt')) if os.path.exists(
        os.path.join(run, 'sources_sha256_start_A.txt')) else None
    sB = hashes(os.path.join(run, 'sources_sha256_end_B.txt')) if os.path.exists(
        os.path.join(run, 'sources_sha256_end_B.txt')) else None
    # prereg §4(b): Lean sources (code/lean) unchanged between the start of record A and the end of record B
    def lean_only(d):
        return {p: v for p, v in d.items() if p.startswith('code/lean/')}
    stable = sA is not None and sB is not None and lean_only(sA) == lean_only(sB) and len(lean_only(sA)) == len(cur)
    scripts_changed = sorted(p for p in (set(sA or {}) | set(sB or {})) if not p.startswith('code/lean/')
                             and (sA or {}).get(p) != (sB or {}).get(p))
    diffinfo = {}
    for p in ['code/lean/Goldbach/TheoremA.lean', 'code/lean/Goldbach/Cert/Compose.lean']:
        ro = rule_Rprime(read(os.path.join(base_dir, p))).split('\n')
        rn = rule_Rprime(read(os.path.join(ROOT, p))).split('\n')
        dl = [l for l in difflib.unified_diff(ro, rn, lineterm='', n=0) if l[:1] in '+-' and l[:3] not in ('+++', '---')]
        diffinfo[p] = {'removed_code_lines': sum(1 for l in dl if l.startswith('-')),
                       'added_code_lines': sum(1 for l in dl if l.startswith('+'))}
    M['sources'] = {'changed': changed, 'expected': CHANGED, 'added': added, 'removed': removed,
                    'comment_only': co, 'literal_rule': lit, 'tree_start_A_equals_end_B': stable,
                    'info_scripts_changed_between_A_and_B': scripts_changed,
                    'changed_sha256': {p: cur[p] for p in changed}, 'info_code_diff_counts': diffinfo,
                    'n_scanned': len(cur)}
    crit['b_sources'] = bool(changed == CHANGED and not added and not removed and stable
                             and all(v['stripped_equal'] for v in co.values())
                             and all(v['rule_ok'] for v in lit.values()))

    # (c) build
    bl = [l.strip() for l in read(os.path.join(out, 'build_list.txt')).splitlines() if l.strip()]
    bo = read(os.path.join(out, 'build.out')) if os.path.exists(os.path.join(out, 'build.out')) else ''
    be = read(os.path.join(out, 'build.err')) if os.path.exists(os.path.join(out, 'build.err')) else ''
    ball = bo + '\n' + be
    built = re.findall(r'\[\d+/\d+\] Built (\S+)', ball)
    exits = re.findall(r'^== lake build (\S+)(?: \(root\))? exit=(\d+)', bo, re.M)
    n_completed = ball.count('Build completed successfully')
    bset = set(built)
    M['build'] = {'list_n': len(bl), 'n_lake_calls': len(exits), 'all_exit_0': bool(exits) and all(e == '0' for _, e in exits),
                  'error_lines': count_error_lines(ball), 'sorry_warnings': count_sorry_warnings(ball),
                  'completed_lines': n_completed, 'n_built': len(built), 'n_built_distinct': len(bset),
                  'missing_from_built': sorted(set(bl) - bset), 'built_outside_list': sorted(bset - set(bl) - {'Goldbach'}),
                  'root_built': 'Goldbach' in bset, 'step_exit': calls.get('build', {}).get('exit'),
                  'seconds': calls.get('build', {}).get('seconds')}
    b = M['build']
    crit['c_build'] = bool(b['step_exit'] == 0 and b['all_exit_0'] and b['n_lake_calls'] == len(bl) + 1
                           and b['error_lines'] == 0 and b['sorry_warnings'] == 0 and n_completed == len(bl) + 1
                           and not b['missing_from_built'] and not b['built_outside_list'] and b['root_built'])

    # (d') token + semantic + raw info
    thits = {}
    for p in lean_files(LEAN):
        h = token_hits(read(p))
        if h:
            thits[os.path.relpath(p, LEAN).replace(os.sep, '/')] = h
    chk = read(os.path.join(out, 'check.out')) if os.path.exists(os.path.join(out, 'check.out')) else ''
    d2ok, d2det = d2_eval(chk, E_NAMES)
    raw = []
    for p in lean_files(LEAN):
        for i, l in enumerate(read(p).splitlines(), 1):
            if raw_hit(l):
                raw.append((os.path.relpath(p, LEAN).replace(os.sep, '/'), l.strip()[:160]))
    frozen = set()
    with tarfile.open(TAR, 'r:gz') as tf:
        for m in tf.getmembers():
            if m.name.startswith('code/lean/') and m.name.endswith('.lean'):
                for l in tf.extractfile(m).read().decode('utf-8').splitlines():
                    if raw_hit(l):
                        frozen.add((m.name[len('code/lean/'):], l.strip()[:160]))
    M['d_prime'] = {'i_token_hits': thits, 'i_n_files': len(lean_files(LEAN)),
                    'ii_audit': d2det['audit'], 'ii_axiom_decls': d2det['axiom_decls'],
                    'ii_check_exit': calls.get('check', {}).get('exit'),
                    'iii_raw_grep_info': {'n_hits': len(raw), 'hits_not_in_frozen': sorted(set(raw) - frozen),
                                          'n_frozen_hits': len(frozen)}}
    crit['d_prime'] = bool(not thits and d2ok and calls.get('check', {}).get('exit') == 0)

    # (e) axioms
    _, _, axs, _, _ = parse_check(chk)
    M['axioms'] = {n: (axs.get(n) if axs.get(n) is not None else 'MISSING') for n in E_NAMES}
    crit['e_axioms'] = bool(all(axs.get(n) is not None and set(axs[n]) <= STD for n in E_NAMES))

    # (f) types/values vs baseline
    bt, bv, _, _, _ = parse_check(read(os.path.join(run, 'baseline', 'check.out')))
    nt, nv, _, _, _ = parse_check(chk)
    fdet = {}
    for n in T_NAMES:
        e = 'T:' + n in LIT_ENTRIES
        b0, n0 = bt.get(n), nt.get(n)
        fdet['T:' + n] = (b0 is not None and n0 is not None and b0[0] == n0[0] and lit_compare(b0[1], n0[1], e))
    for n in V_NAMES:
        fdet['V:' + n] = lit_compare(bv.get(n), nv.get(n), True)
    fa = nt.get('Goldbach.Final.final_theoremA')
    fc = nt.get('Goldbach.Final.final_corollaryC')
    lu = nt.get('Goldbach.Analytic.lemmaU_main')
    fdet['final_theoremA_hyps'] = fa is not None and all(s in fa[1] for s in ['Goldbach.GRHHyp', 'Goldbach.D1_used', 'Goldbach.D2_BW'])
    fdet['final_corollaryC_hyps'] = fc is not None and all(s in fc[1] for s in ['Goldbach.GRHHyp', 'Goldbach.D1_used', 'Goldbach.D2_BW', 'Goldbach.BinaryGoldbachUpTo'])
    fdet['lemmaU_main_NstarU'] = lu is not None and 'Goldbach.Cert.Box.NstarU ≤ N' in lu[1] and '1 ≤ N' not in lu[1]
    M['hypotheses'] = fdet
    M['types_new'] = {k: (v[1] if v else None) for k, v in nt.items()}
    M['values_new'] = nv
    crit['f_hypotheses'] = bool(all(fdet.values()))

    # (g) leanchecker + root replay
    g = {}
    gok = True
    for m in CHANGED_MODS:
        tag = 'lc_' + m.replace('.', '_')
        so = read(os.path.join(out, tag + '.out')) if os.path.exists(os.path.join(out, tag + '.out')) else None
        se = read(os.path.join(out, tag + '.err')) if os.path.exists(os.path.join(out, tag + '.err')) else None
        ex = calls.get(tag, {}).get('exit')
        good = ex == 0 and se is not None and se.strip() == '' and so is not None and ('replaying ' + m) in so
        g[m] = {'exit': ex, 'stderr_empty': se is not None and se.strip() == '', 'stdout': (so or '').strip()[:200], 'ok': good}
        gok = gok and good
    so = read(os.path.join(out, 'replay_root.out')) if os.path.exists(os.path.join(out, 'replay_root.out')) else ''
    se = read(os.path.join(out, 'replay_root.err')) if os.path.exists(os.path.join(out, 'replay_root.err')) else 'x'
    rr = calls.get('replay_root', {}).get('exit') == 0 and se.strip() == '' and 'M8B_ROOT_OK Goldbach' in so
    g['root_replay'] = {'exit': calls.get('replay_root', {}).get('exit'), 'stdout': so.strip()[:300], 'ok': rr}
    M['leanchecker'] = g
    crit['g_leanchecker'] = bool(gok and rr)

    # (h) values
    cm = json.load(open(os.path.join(run, 'cert', 'cert_metrics.json'), encoding='utf-8'))
    cm1 = json.load(open(os.path.join(A1_RUN, 'cert', 'cert_metrics.json'), encoding='utf-8'))
    box = read(os.path.join(LEAN, 'Goldbach', 'Cert', 'BoxLemmaU.lean'))
    comp = read(os.path.join(LEAN, 'Goldbach', 'Cert', 'Compose.lean'))
    m1 = re.search(r'noncomputable def A0I : ℝ := (\d+) / (\d+)', box)
    A0I_lean = str(F(int(m1.group(1)), int(m1.group(2)))) if m1 else None
    m2 = re.search(r'theorem C_le_C_I [\s\S]*?Nterm ≤ \((\d+) / (\d+) : ℝ\) := by', comp)
    R_lean = F(int(m2.group(1)), int(m2.group(2))) if m2 else None
    blk = extract_block(comp)
    blk_sha = sha(blk.encode('utf-8')) if blk else None
    newb = read(os.path.join(run, 'cert', 'compose_iplus_block.lean.txt'))
    oldb = read(os.path.join(A1_RUN, 'cert', 'compose_iplus_block.lean.txt'))
    nl, ol = newb.split('\n'), oldb.split('\n')
    dlines = [i for i in range(max(len(nl), len(ol))) if (nl[i] if i < len(nl) else None) != (ol[i] if i < len(ol) else None)]
    one_line = (len(nl) == len(ol) and len(dlines) == 1 and ol[dlines[0]].startswith('hypothesis. `C_le_C_A`')
                and nl[dlines[0]].startswith('hypothesis. `C_le_C_A`'))
    h = {'A0I_generator': cm['A0I'], 'A0I_asama1': cm1['A0I'], 'A0I_lean': A0I_lean,
         'R_new_generator': cm['R_new'], 'R_new_asama1': cm1['R_new'], 'R_lean': str(R_lean) if R_lean else None,
         'current_equals_generated': cm.get('current_equals_generated'),
         'compose_block_sha256_file': blk_sha, 'compose_block_sha256_generator': cm.get('compose_block_sha256'),
         'generator_block_file_sha256': sha(newb.encode('utf-8')),
         'block_diff_vs_asama1_lines': [i + 1 for i in dlines], 'block_one_docstring_line': one_line,
         'cert_step_exit': calls.get('cert', {}).get('exit')}
    M['values'] = h
    crit['h_values'] = bool(cm['A0I'] == '326443/100000' == cm1['A0I'] == A0I_lean
                            and cm['R_new'] == '776861545863/250000000000' == cm1['R_new'] == h['R_lean']
                            and cm.get('current_equals_generated') is True and blk_sha is not None
                            and blk_sha == cm.get('compose_block_sha256') == h['generator_block_file_sha256']
                            and one_line and h['cert_step_exit'] == 0)

    # (i) negative tests
    mk = json.load(open(os.path.join(out, 'neg', 'mkneg.json'), encoding='utf-8'))
    ni = {}
    for v in ['P', 'N1', 'N2']:
        so = read(os.path.join(out, 'neg_%s.out' % v)) if os.path.exists(os.path.join(out, 'neg_%s.out' % v)) else ''
        errs = [int(x) for x in re.findall(r':(\d+):\d+: error', so)]
        ni[v] = {'exit': calls.get('neg_' + v, {}).get('exit'), 'error_lines': errs,
                 'bridge_first_line': mk[v]['bridge_first_line'], 'replacements': mk[v]['replacements']}
    iok = (ni['P']['exit'] == 0 and not ni['P']['error_lines']
           and ni['N1']['exit'] not in (0, None) and ni['N2']['exit'] not in (0, None)
           and ni['N1']['replacements'].get(NEW_LIT) == 2 and ni['N2']['replacements'].get('4 * 10 ^ 18', 0) >= 1
           and all(ni[v]['error_lines'] and min(ni[v]['error_lines']) >= ni[v]['bridge_first_line'] for v in ['N1', 'N2']))
    M['negative_tests'] = ni
    crit['i_negative'] = bool(iok)

    # (j) C_le_C_A
    t = nt.get('Goldbach.Cert.Sharp.C_le_C_A')
    tb = bt.get('Goldbach.Cert.Sharp.C_le_C_A')
    R = F(cm['R_new'])
    j = {'type_forall': t[0] if t else None, 'type_equal_baseline': t is not None and tb is not None and t == tb,
         'type_ends_with_C_A': t is not None and t[1].rstrip().endswith('≤ Goldbach.C_A'),
         'C_A_value': nv.get('Goldbach.C_A'), 'axioms': axs.get('Goldbach.Cert.Sharp.C_le_C_A'),
         'R_new_le_311_100': R <= F(311, 100), 'margin_311_100_minus_R_new': str(F(311, 100) - R),
         'margin_decimal': float(F(311, 100) - R)}
    M['C_le_C_A'] = j
    crit['j_C_le_C_A'] = bool(t is not None and t[0] == 'forall=false' and j['type_equal_baseline'] and j['type_ends_with_C_A']
                              and j['C_A_value'] == NEW_LIT and j['axioms'] is not None and set(j['axioms']) <= STD
                              and j['R_new_le_311_100'])

    # information
    st = os.path.join(LEAN, 'Goldbach', 'Statement.lean')
    stb = os.path.join(base_dir, 'code/lean/Goldbach/Statement.lean')
    M['info'] = {
        'Statement_full_sha256_new': sha_file(st), 'Statement_full_sha256_base': sha_file(stb),
        'Statement_stripped_R1_R5_sha256_new': sha(lean_rule(open(st, 'rb').read().decode('utf-8')).encode('utf-8')),
        'Statement_stripped_R1_R5_sha256_base': sha(lean_rule(open(stb, 'rb').read().decode('utf-8')).encode('utf-8')),
        'StatementBridge_full_sha256': sha_file(os.path.join(LEAN, 'Goldbach', 'StatementBridge.lean')),
        'C_lean_upper': cm['R_new'], 'C_lean_upper_decimal': float(R), 'C_A': '311/100',
        'margin_311_100_minus_C_lean_upper': str(F(311, 100) - R), 'build_modules': len(bl),
        'build_seconds': calls.get('build', {}).get('seconds'),
    }
    M['criteria'] = crit
    M['all_criteria_true'] = all(crit.values())
    write(os.path.join(run, 'metrics.json'), json.dumps(M, indent=1, ensure_ascii=False))
    print(json.dumps(crit))
    if not M['all_criteria_true']:
        write(os.path.join(run, 'FAILED.txt'), 'FAILED — on kayitli olcut(ler) tutmadi: ' +
              ', '.join(k for k, v in crit.items() if not v) + '\nAyrinti: metrics.json\n')
    return 0


def main():
    if len(sys.argv) < 2:
        raise SystemExit(__doc__)
    c = sys.argv[1]
    if c == 'topo':
        cmd_topo(sys.argv[2])
    elif c == 'snapshot':
        cmd_snapshot(sys.argv[2], sys.argv[3])
    elif c == 'frozenbox':
        cmd_frozenbox(sys.argv[2])
    elif c == 'mkcheck':
        cmd_mkcheck(sys.argv[2], sys.argv[3])
    elif c == 'mkneg':
        cmd_mkneg(sys.argv[2])
    elif c == 'scan':  # information only: d'(i) token scan of the current tree (same function as in metrics)
        tot = 0
        for p in lean_files(LEAN):
            h = token_hits(read(p))
            tot += len(h)
            if h:
                print('IP2_SCAN_HIT', os.path.relpath(p, LEAN), h)
        print('IP2_SCAN files=%d hits=%d' % (len(lean_files(LEAN)), tot))
    elif c == 'srccheck':  # information only: rules of criterion (b) on the current tree vs <base_dir>
        base_dir = sys.argv[2]
        for p in Y_FILES:
            o, n = read(os.path.join(base_dir, p)), read(os.path.join(ROOT, p))
            print('IP2_SRC Y', p, 'stripped_equal=%s' % (rule_Rprime(o) == rule_Rprime(n)), 'full_changed=%s' % (o != n))
        for p, k in LIT_RULE.items():
            ro, rn = rule_Rprime(read(os.path.join(base_dir, p))), rule_Rprime(read(os.path.join(ROOT, p)))
            print('IP2_SRC K', p, 'old_count=%d' % ro.count(OLD_LIT), 'rule_ok=%s' % (ro.count(OLD_LIT) == k and rn == ro.replace(OLD_LIT, NEW_LIT)))
        base = hashes(sys.argv[3])
        cur = scan_sources(LEAN)
        print('IP2_SRC changed_equals_expected=%s' % (sorted(p for p in cur if base.get(p) != cur[p]) == CHANGED),
              sorted(p for p in cur if base.get(p) != cur[p]))
    elif c == 'drytok':
        cmd_drytok(sys.argv[2])
    elif c == 'drylean':
        cmd_drylean(*sys.argv[2:6])
    elif c == 'metrics':
        ap = argparse.ArgumentParser()
        ap.add_argument('--run', required=True)
        ap.add_argument('--out', required=True)
        ap.add_argument('--big', required=True)
        ap.add_argument('--seed', type=int, default=0)
        sys.exit(cmd_metrics(ap.parse_args(sys.argv[2:])))
    else:
        raise SystemExit('unknown subcommand ' + c)


if __name__ == '__main__':
    main()
