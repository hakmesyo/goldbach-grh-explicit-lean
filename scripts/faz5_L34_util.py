"""faz5_L34 (gonderim oncesi son temiz derleme + leanchecker + olcumler, C_A = 311/100) yardimcilari ve olcutleri.

On kayit: definitions.md Surum 1.5d (1.5c/1.5b ile), reviews/20261201-1600-critic.md "L34 brief'i"; kosu klasorundeki
prereg.md (+ ekler) orchestrator tarafindan kosudan ONCE yazilir. Kaynak tabani: SRC_FREEZE (L34 hazirlik turu).
Betik tabani: SCRIPTS_FREEZE (kuru sinamadan hemen sonra alinan sha listesi; her fazin basinda, metrics'ten once ve
SONRA yeniden olculur; esitlik olcuttur).
Python: <data>/venv/Scripts/python.exe -B code/scripts/faz5_L34_util.py <alt komut> ...

Alt komutlar
  verify <src|scripts> <run> <label>     sha listesi yeniden olculur -> <run>/verify_<src|scripts>_<label>.json; exit 0 = esit
  prereg <run>                           prereg.md ve BUTUN prereg*.md eklerinin sha'si kayitli sha ile (CR yok) -> exit
  topo <run>                             m8a_util.py topo (degistirilmeden) -> <run>/build_order.txt, outside_closure.txt;
                                         <run>/outside_order.txt (kapanis disi moduller, bagimliliklar once)
  mkcheck <mode> <out_lean> <out_json>   denetim dosyasi = baslik + faz5_L34_check_body.lean + taban bildirimleri + cagrilar
                                         (mode: real | dry_eqv | dry_ax_clean | dry_ax_sorry | dry_ax_axiom)
  mkneg <outdir>                         negatif testler: P, N1 (31/10), N2a (X0 4*10^17), N2b (BinaryGoldbachUpTo sinir),
                                         CA311 (pozitif kontrol), CA310 (C_A := 310/100 iken C_le_C_A derlenmez)
  drytok <out_json>                      python kuru sinamalari: d'(i) dort durum, sorry sayimi, olcut fonksiyonlari
  drylean <dir> <tok_json> <lake_sorry_out> <out_txt> <out_json>   Lean kuru sinamalarinin degerlendirmesi; ozet
  olean <out_list>                       .lake/build altindaki her .olean'in sha256 listesi
  metrics <phase> --run R --big B [--seed N]   phase: build | lc | check  -> <run>/metrics_<phase>.json
  final --run R [--pre]                  metrics_build/lc/check + betik/kaynak dogrulamalari. --pre: <run>/metrics_final_pre.json,
                                         FAILED.txt YAZILMAZ; --pre olmadan: <run>/metrics.json ve herhangi bir olcut false
                                         ise FAILED.txt'ye satir EKLENIR (ekleme kipi; definitions.md Surum 1.5f, critic 1700 C1)
  bsrc <tree_root> <out_json>            (b) kaynak agaci olcutu (Surum 1.5f; critic 1700 C2) verilen agaca karsi (kuru sinama
                                         ve bilgi); check fazinda olcut olarak metrics_check icinde hesaplanir
  drysynth <dir> <out_json>              kuru sinama ekleri (python): (b) gercek agac -> true; (b) sentetik agac (Hypotheses
                                         D2_BW govdesi degisik) -> false; final sentetik kosu klasorleri (gecen / bozuk)
Hazirlik-2 (results/L34_prep2/20261201-160840) degisiklikleri: PREP yolu; final --pre ve FAILED ekleme kipi; (b) olcutu;
Statement/Hypotheses def govdeleri f' girdisi; tam aksiyom taramasi Pilot'u kapsar; taban metni aramasi (sha denetimli).
Deterministik; rastgelelik yok.
"""
import argparse
import difflib
import hashlib
import json
import os
import re
import subprocess
import sys
import tarfile
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from faz5_iplus2_util import classify, token_hits, lean_files, rule_Rprime, import_graph  # noqa: E402 (degistirilmeden)
from faz5_iplus2_util import extract_block as iplus_extract_block  # noqa: E402
from m8a_util import parse_log, closure  # noqa: E402 (degistirilmeden)
from L34_prep_util import renamed_expected, RENAMES  # noqa: E402 (degistirilmeden; T2 kurali, (b) iki adim)

ROOT = os.path.abspath(os.path.join(HERE, '..', '..')).replace('\\', '/')
LEAN = ROOT + '/code/lean'
BODY = HERE + '/faz5_L34_check_body.lean'
BUILD_DIR = '<data>/cache/lean/.lake/build'
PKG_DIR = '<data>/cache/lean/.lake/packages'
PREP = ROOT + '/results/L34_prep2/20261201-160840'
SRC_FREEZE = PREP + '/source_freeze_sha256.txt'
SCRIPTS_FREEZE = PREP + '/scripts_freeze_sha256.txt'
# Asama 2 tabani (definitions.md 1.5d (f'): dondurulmus Asama 2 taban kaynagi; mekanik)
A2_RUN = ROOT + '/results/faz5_iplus2/20261201-135324'
A2_BASE_DIR = '<data>/results_big/faz5_iplus2/20261201-135324/base'
A2_BASE_LIST = A2_RUN + '/base_sources_sha256.txt'
A2_END_LIST = A2_RUN + '/sources_sha256_end_B.txt'
A2_BASELINE_CHECK = A2_RUN + '/baseline/check.out'
# taban metni arama sirasi (her durumda sha = A2_BASE_LIST girdisi olmali): Asama 2 taban kopyasi, L34_prep ve L34_prep2
# duzenleme-oncesi kopyalari (kaynak duzeltmelerinden once alindi), guncel dosya
PREP1_PRE_EDIT = '<data>/results_big/L34_prep/20261201-150405/base_pre_edit'
PREP2_PRE_EDIT = '<data>/results_big/L34_prep2/20261201-160840/pre_edit'
BASE_CANDIDATES = [('asama2_base_copy', A2_BASE_DIR), ('l34_prep_pre_edit_copy', PREP1_PRE_EDIT),
                   ('l34_prep2_pre_edit_copy', PREP2_PRE_EDIT), ('current_file', ROOT)]
# (b) kaynak agaci olcutu (definitions.md Surum 1.5f; K5 eki: kume degismez)
_G = 'code/lean/Goldbach/'
B_LIT = {_G + 'Statement.lean': 2, _G + 'Final.lean': 2, _G + 'Elementary/Chebyshev.lean': 3}
B_COMMENT_ONLY = [_G + 'Cert/Close2cBasic.lean', _G + 'Analytic/LemmaUAnalytic.lean', _G + 'Basic.lean',
                  _G + 'Cert/Close2c.lean', _G + 'Cert/Close2d.lean', _G + 'Analytic/Montage.lean',
                  _G + 'Cert/Const44Axioms.lean', _G + 'Hypotheses.lean', _G + 'Analytic/VarAssembly.lean']
B_TWO_STEP = [_G + 'TheoremA.lean', _G + 'Cert/Compose.lean']
B_SET = sorted(list(B_LIT) + B_COMMENT_ONLY + B_TWO_STEP)
PILOT_MODULES = ['Goldbach.Pilot.GammaDecay', 'Goldbach.Pilot.Landau', 'Goldbach.Pilot.LowerBoundL',
                 'Goldbach.Pilot.Parseval', 'Goldbach.Pilot.RectResidue']
TAR = '<data>/frozen/lean_v8_1/lean_v8_1_src_20261130-172855.tar.gz'
MATHLIB_LIST_SHA = '4ff47481f84e7410951164f24507ff6dbfe7a3a183b6890b0210c454f80eb585'  # claims #364
STD = {'propext', 'Classical.choice', 'Quot.sound'}
OLD_LIT, NEW_LIT = '22 / 5', '311 / 100'

# (f') girdiler: (tur, hedef sabit, kaynak dosya, kisa ad, tabandaki beklenen 22 / 5 sayisi)
F_ENTRIES = [
    ('value', 'Goldbach.C_A', 'code/lean/Goldbach/TheoremA.lean', 'C_A', 1),
    ('value', 'Goldbach.TheoremA_used', 'code/lean/Goldbach/TheoremA.lean', 'TheoremA_used', 1),
    ('value', 'Goldbach.CorollaryC_used', 'code/lean/Goldbach/TheoremA.lean', 'CorollaryC_used', 1),
    ('value', 'Goldbach.TheoremA_final', 'code/lean/Goldbach/TheoremA.lean', 'TheoremA_final', 1),
    ('value', 'Goldbach.CorollaryC_final', 'code/lean/Goldbach/TheoremA.lean', 'CorollaryC_final', 1),
    ('value', 'Statement.mainTheorem', 'code/lean/Goldbach/Statement.lean', 'mainTheorem', 1),
    ('value', 'Statement.corollary', 'code/lean/Goldbach/Statement.lean', 'corollary', 1),
    ('type', 'Goldbach.Final.final_theoremA', 'code/lean/Goldbach/Final.lean', 'final_theoremA', 1),
    ('type', 'Goldbach.Final.final_corollaryC', 'code/lean/Goldbach/Final.lean', 'final_corollaryC', 1),
    ('type', 'Goldbach.Analytic.LowOrder.theoremA_used_holds', 'code/lean/Goldbach/Analytic/Montage.lean',
     'theoremA_used_holds', 0),
    ('type', 'Goldbach.Analytic.LowOrder.corollaryC_used_holds', 'code/lean/Goldbach/Analytic/Montage.lean',
     'corollaryC_used_holds', 0),
    ('type', 'StatementBridge.mainTheorem_holds', 'code/lean/Goldbach/StatementBridge.lean', 'mainTheorem_holds', 0),
    ('type', 'StatementBridge.corollary_holds', 'code/lean/Goldbach/StatementBridge.lean', 'corollary_holds', 0),
    ('type', 'Goldbach.Analytic.LowOrder.Splus_bound', 'code/lean/Goldbach/Analytic/LowOrder.lean', 'Splus_bound', 0),
    ('type', 'Goldbach.Analytic.lemmaU_main', 'code/lean/Goldbach/Analytic/LemmaUAnalytic.lean', 'lemmaU_main', 0),
    ('type', 'Goldbach.Cert.Sharp.C_le_C_A', 'code/lean/Goldbach/Cert/Compose.lean', 'C_le_C_A', 0),
    ('type', 'Goldbach.Cert.Sharp.C_le_C_I', 'code/lean/Goldbach/Cert/Compose.lean', 'C_le_C_I', 0),
]
# Surum 1.5f: Statement.lean ve Hypotheses.lean'deki BUTUN `def` govdeleri (ad-duzeyi karsilastirma boslugu; critic 1700 C2)
DEF_LISTS = {
    'code/lean/Goldbach/Statement.lean': ('Statement', ['GRH', 'IsSumOfTwoPrimes', 'E', 'BinaryGoldbachUpTo', 'bmorZeroSet',
                                                        'zeroCountL', 'bwZeroSet', 'zeroCountZeta', 'bmorEll', 'D1_BMOR',
                                                        'D2_BW', 'mainTheorem', 'corollary']),
    'code/lean/Goldbach/Hypotheses.lean': ('Goldbach', ['bmorZeroSet', 'zeroCountL', 'bwZeroSet', 'zeroCountZeta', 'bmorEll',
                                                        'D1_BMOR', 'D1_used', 'D2_BW', 'BinaryGoldbachUpTo']),
}
for _rel, (_ns, _names) in DEF_LISTS.items():
    for _n in _names:
        if not any(e[1] == _ns + '.' + _n for e in F_ENTRIES):
            F_ENTRIES.append(('value', _ns + '.' + _n, _rel, _n, 0))
# (e) adlandirilmis bildirimler (faz5_iplus2 E_NAMES; T2 sonrasi _v13 adlari + eski adlar (deprecated alias))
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
    'Goldbach.Cert.Sharp.C_le_C_A_v13_of_step2b', 'Goldbach.theoremA_final_iff', 'Goldbach.theoremA_used_iff',
    'Goldbach.C_A6sharp_le_C_A_v13', 'Goldbach.C_A6sharp_coarse_le_C_A_v13', 'Goldbach.C_A_v13_sub_A6sharp_coarse',
    'Goldbach.C_A_le_C_A_v11', 'Goldbach.C_A_le_C_A_v13',
    'Goldbach.Cert.Sharp.C_le_C_A_of_step2b', 'Goldbach.C_A6sharp_le_C_A', 'Goldbach.C_A6sharp_coarse_le_C_A',
    'Goldbach.C_A_sub_A6sharp_coarse',
]
MAIN_THEOREMS = ['Goldbach.Final.final_theoremA', 'Goldbach.Final.final_corollaryC',
                 'Goldbach.Analytic.LowOrder.theoremA_used_holds', 'Goldbach.Analytic.LowOrder.corollaryC_used_holds',
                 'StatementBridge.mainTheorem_holds', 'StatementBridge.corollary_holds']
INFO_TYPES = [e[1] for e in F_ENTRIES if e[0] == 'type']
INFO_VALUES = [e[1] for e in F_ENTRIES if e[0] == 'value']


# ------------------------------------------------------------------ small helpers
def sha(b):
    return hashlib.sha256(b).hexdigest()


def sha_file(p):
    with open(p, 'rb') as f:
        return sha(f.read())


def read(p, default=None):
    if default is not None and not os.path.exists(p):
        return default
    with open(p, 'rb') as f:
        return f.read().decode('utf-8', errors='replace')


def write(p, s):
    os.makedirs(os.path.dirname(os.path.abspath(p)), exist_ok=True)
    with open(p, 'w', encoding='utf-8', newline='\n') as f:
        f.write(s)


def append(p, s):
    """append mode (FAILED.txt: earlier lines are never overwritten; critic 1700 C1)."""
    os.makedirs(os.path.dirname(os.path.abspath(p)), exist_ok=True)
    with open(p, 'a', encoding='utf-8', newline='\n') as f:
        f.write(s)


def wjson(p, obj):
    write(p, json.dumps(obj, indent=1, ensure_ascii=False) + '\n')


def rjson(p):
    if not os.path.exists(p):
        return None
    return json.loads(read(p))


def sha_list(p):
    d = {}
    for line in read(p).splitlines():
        m = re.match(r'^([0-9a-f]{64}) \*(.+?)\s*$', line)
        if m:
            d[m.group(2)] = m.group(1)
    return d


def src_tree():
    out = {}
    for dp, dn, fn in os.walk(LEAN):
        dn[:] = sorted(d for d in dn if d != '.lake')
        for f in sorted(fn):
            if f.endswith('.lean') or f.startswith('lakefile') or f in ('lean-toolchain', 'lake-manifest.json'):
                p = os.path.join(dp, f)
                out['code/lean/' + os.path.relpath(p, LEAN).replace(os.sep, '/')] = sha_file(p)
    return out


def count_errors(text):
    """error lines in lake/lean output: `error:` at line start, `: error` after a position, or a failed job (✖)."""
    n = 0
    for l in text.splitlines():
        if re.match(r'^\s*error\b', l) or re.search(r':\d+:\d+: error\b', l) or ': error:' in l or l.startswith('✖'):
            n += 1
    return n


def count_sorry(text):
    """both forms (definitions.md 1.5c/1.5d): declaration uses 'sorry'  and  declaration uses `sorry`."""
    return text.count("declaration uses 'sorry'") + text.count('declaration uses `sorry`')


# ------------------------------------------------------------------ verify / prereg / topo
def cmd_verify(kind, run, label):
    lst = SRC_FREEZE if kind == 'src' else SCRIPTS_FREEZE
    want = sha_list(lst)
    if kind == 'src':
        got = src_tree()
        diff = sorted(k for k in set(want) | set(got) if want.get(k) != got.get(k))
    else:
        got = {}
        for rel in want:
            p = os.path.join(ROOT, rel)
            got[rel] = sha_file(p) if os.path.exists(p) else None
        diff = sorted(k for k in want if want[k] != got[k])
    res = {'kind': kind, 'label': label, 'freeze_list': lst, 'freeze_list_sha256': sha_file(lst), 'n_frozen': len(want),
           'n_measured': len(got), 'differ': diff, 'equal': not diff and len(want) > 0}
    wjson(os.path.join(run, 'verify_%s_%s.json' % (kind, label)), res)
    print('L34_VERIFY %s %s equal=%s differ=%s' % (kind, label, res['equal'], diff[:5]))
    sys.exit(0 if res['equal'] else 1)


def prereg_check(run):
    pre, ok = {}, True
    names = sorted(f[:-3] for f in os.listdir(run) if f.startswith('prereg') and f.endswith('.md'))
    for nm in names:
        raw = open(os.path.join(run, nm + '.md'), 'rb').read()
        q = os.path.join(run, nm + '_sha256.txt')
        rec = read(q).split()[0] if os.path.exists(q) and read(q).split() else ''
        pre[nm] = {'sha256': sha(raw), 'recorded': rec, 'match': sha(raw) == rec, 'has_CR': b'\r' in raw}
        ok = ok and sha(raw) == rec and b'\r' not in raw
    ok = ok and 'prereg' in pre
    return bool(ok), pre


def cmd_prereg(run):
    ok, pre = prereg_check(run)
    print('L34_PREREG ok=%s %s' % (ok, json.dumps(pre)))
    sys.exit(0 if ok else 1)


def cmd_topo(run):
    py = sys.executable
    r = subprocess.run([py, '-B', os.path.join(HERE, 'm8a_util.py'), 'topo', LEAN, os.path.join(run, 'build_order.txt'),
                        os.path.join(run, 'outside_closure.txt')], capture_output=True, text=True)
    print(r.stdout.strip(), r.stderr.strip())
    if r.returncode != 0:
        sys.exit(r.returncode)
    outside = [l.strip() for l in read(os.path.join(run, 'outside_closure.txt')).splitlines()
               if l.strip() and not l.startswith('#')]
    g = import_graph(LEAN)
    order, seen = [], set()

    def visit(m):
        if m in seen or m not in g:
            return
        seen.add(m)
        for d in g[m]:
            if d in outside:
                visit(d)
        if m in outside:
            order.append(m)
    for m in sorted(outside):
        visit(m)
    write(os.path.join(run, 'outside_order.txt'), ''.join(m + '\n' for m in order))
    print('L34_TOPO outside=%d' % len(order))


# ------------------------------------------------------------------ base extraction (f')
def base_source(rel):
    """Asama 2 base text of <rel>: the first candidate copy (BASE_CANDIDATES: Asama 2 base copy, L34_prep and L34_prep2
    pre-edit copies, current file) whose sha256 equals the Asama 2 base list entry (base_sources_sha256.txt); if none
    does, the first existing candidate is returned with sha_ok = False."""
    lst = sha_list(A2_BASE_LIST)
    first = None
    for origin, d in BASE_CANDIDATES:
        p = os.path.join(d, rel)
        if not os.path.exists(p):
            continue
        raw = open(p, 'rb').read()
        rec = (raw.decode('utf-8'), {'path': p.replace('\\', '/'), 'origin': origin, 'sha256': sha(raw),
                                     'base_list_sha256': lst.get(rel), 'sha_ok': lst.get(rel) == sha(raw)})
        if rec[1]['sha_ok']:
            return rec
        if first is None:
            first = rec
    if first is None:
        raise ValueError('no base candidate for ' + rel)
    return first


def code_blank(text):
    """comments -> spaces (newlines kept); strings kept as code."""
    t = text.replace('\r\n', '\n').replace('\r', '\n')
    cls = classify(t)
    return ''.join(ch if (k != 'm' or ch == '\n') else ' ' for ch, k in zip(t, cls))


OPEN_PAIRS = {'(': ')', '[': ']', '{': '}', '⟨': '⟩'}


def split_top(s, tok):
    """index of the first occurrence of tok at bracket depth 0 (tok ':' never matches ':=')."""
    depth, i = 0, 0
    while i < len(s):
        c = s[i]
        if c in OPEN_PAIRS:
            depth += 1
        elif c in OPEN_PAIRS.values():
            depth -= 1
        elif depth == 0 and s.startswith(tok, i):
            if tok == ':' and s.startswith(':=', i):
                i += 2
                continue
            return i
        i += 1
    return -1


DECL_RE = r'^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable)\s+)*(def|theorem|lemma|abbrev)\s+%s(?=[\s:({\[])'


def extract_decl(text, short):
    """Mechanical extraction of the declaration <short> from Lean source text: scope (namespace/section stack and the
    `open` lines in force), `open … in` / `set_option … in` prefixes, binders, type, body (def)."""
    code = code_blank(text)
    lines = code.split('\n')
    pat = re.compile(DECL_RE % re.escape(short))
    hits = [i for i, l in enumerate(lines) if pat.match(l)]
    if len(hits) != 1:
        raise ValueError('declaration %s: %d matches' % (short, len(hits)))
    k = hits[0]
    scopes = [['root', None, []]]
    for l in lines[:k]:
        s = l.rstrip()
        if not s or s[0].isspace():
            continue
        m = re.match(r'^namespace\s+(\S+)$', s)
        if m:
            scopes.append(['ns', m.group(1), []])
            continue
        if re.match(r'^(noncomputable\s+)?section(\s+\S+)?$', s):
            scopes.append(['sec', s, []])
            continue
        if re.match(r'^end(\s+\S+)?$', s):
            if len(scopes) > 1:
                scopes.pop()
            continue
        if re.match(r'^open\s', s) and not re.search(r'\sin$', s):
            scopes[-1][2].append(s)
    prefix = []
    j = k - 1
    while j >= 0:  # `open … in` / `set_option … in` apply to the next command (a docstring belongs to that command)
        s = lines[j].rstrip()
        if not s.strip():
            j -= 1
            continue
        if re.match(r'^open\s.*\sin$', s) or re.match(r'^set_option\s.*\sin$', s):
            prefix.insert(0, s)
            j -= 1
            continue
        break
    e = k + 1
    while e < len(lines) and (not lines[e].strip() or lines[e][0].isspace()):
        e += 1
    decl = '\n'.join(lines[k:e]).rstrip()
    m = pat.match(decl)
    kw = m.group(1)
    rest = decl[m.end():]
    a = split_top(rest, ':=')
    if a < 0:
        raise ValueError('declaration %s: no top-level :=' % short)
    header, body = rest[:a], rest[a + 2:]
    c = split_top(header, ':')
    if c < 0:
        raise ValueError('declaration %s: no top-level :' % short)
    binders, typ = header[:c].strip(), header[c + 1:].strip()
    return {'kw': kw, 'scopes': scopes, 'prefix': prefix, 'binders': binders, 'type': typ, 'body': body.rstrip(),
            'line': k + 1}


def emit_base(ex, kind, defname, transform=None):
    """Lean text of a base definition in the scope of the source declaration. kind 'type': `def <defname> : Prop :=
    ∀ <binders>, <type>`; kind 'value': `def <defname> <binders> : <type> := <body>`. transform: applied to the
    statement text (type for kind 'type', body for kind 'value')."""
    out = ['section  -- L34: isolates file-level `open`s of this block from the next block']
    for sc in ex['scopes']:
        if sc[0] == 'ns':
            out.append('namespace ' + sc[1])
        elif sc[0] == 'sec':
            out.append('section')
        out.extend(sc[2])
    out.extend(ex['prefix'])
    if kind == 'type':
        stmt = ex['type']
        if transform:
            stmt = transform(stmt)
        if ex['binders']:
            out.append('noncomputable def %s : Prop :=\n  ∀ %s,\n  %s' % (defname, ex['binders'], stmt))
        else:
            out.append('noncomputable def %s : Prop :=\n  %s' % (defname, stmt))
    else:
        body = ex['body']
        if transform:
            body = transform(body)
        out.append('noncomputable def %s%s : %s :=%s' % (defname, (' ' + ex['binders']) if ex['binders'] else '',
                                                         ex['type'], body if body.startswith('\n') else ' ' + body))
    for sc in reversed(ex['scopes']):
        if sc[0] == 'ns':
            out.append('end ' + sc[1])
        elif sc[0] == 'sec':
            out.append('end')
    out.append('end')
    return '\n'.join(out) + '\n'


def full_name(ex, defname):
    ns = [sc[1] for sc in ex['scopes'] if sc[0] == 'ns']
    return '.'.join(ns + [defname])


def base_blocks(prefix, transform_kind='lit'):
    """Base declarations for every F_ENTRIES item. transform_kind: 'lit' (22 / 5 -> 311 / 100; the record),
    'id' (no change; taban-taban)."""
    blocks, info, invoc = [], [], []
    for i, (kind, target, rel, short, nlit) in enumerate(F_ENTRIES):
        text, src = base_source(rel)
        ex = extract_decl(text, short)
        stmt = ex['type'] if kind == 'type' else ex['body']
        n_old = stmt.count(OLD_LIT)
        dn = '%s%02d_%s' % (prefix, i, short)
        if transform_kind == 'lit':
            tr = (lambda s: s.replace(OLD_LIT, NEW_LIT))
        else:
            tr = None
        blocks.append(emit_base(ex, kind, dn, tr))
        fn = full_name(ex, dn)
        info.append({'kind': kind, 'target': target, 'base_def': fn, 'source': src, 'decl_line': ex['line'],
                     'old_literal_count': n_old, 'expected_old_literal_count': nlit,
                     'literal_count_ok': n_old == nlit, 'statement_sha256': sha(stmt.encode('utf-8'))})
        invoc.append((kind, target, fn))
    return blocks, info, invoc


CHECK_HEADER = 'import Goldbach\n' + ''.join('import %s\n' % m for m in PILOT_MODULES) + '\n'


def def_names_in(rel):
    """mechanical list of `def`/`abbrev` names declared at the start of a line of <rel> (comments blanked)."""
    code = code_blank(read(os.path.join(ROOT, rel)))
    return [m.group(2) for m in re.finditer(
        r'^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable)\s+)*(def|abbrev)\s+([^\s:({\[]+)', code, re.M)]


def cmd_mkcheck(mode, out_lean, out_json):
    body = read(BODY)
    meta = {'mode': mode, 'body_sha256': sha_file(BODY)}
    if mode == 'real':
        blocks, info, invoc = base_blocks('L34B_', 'lit')
        txt = CHECK_HEADER + body + '\n' + '\n'.join(blocks) + '\n'
        meta['def_lists'] = {rel: {'expected': names, 'found': def_names_in(rel), 'equal': def_names_in(rel) == names}
                             for rel, (_, names) in DEF_LISTS.items()}
        for kind, target, fn in invoc:
            txt += '#l34_eqv %s %s %s\n' % (kind, target, fn)
        txt += '\n#l34_jprime Goldbach.Cert.Sharp.C_le_C_A Goldbach.C_A\n\n'
        txt += '#l34_axioms ' + ' '.join(E_NAMES) + '\n\n'
        txt += '#l34_type ' + ' '.join(INFO_TYPES) + '\n\n'
        txt += '#l34_value ' + ' '.join(INFO_VALUES) + '\n\n'
        txt += '#l34_axscan\n'
        meta['entries'] = info
    elif mode == 'dry_eqv':
        # (i) taban-taban: the same base text elaborated twice (no change) -> eqv true; real comparison (literal) -> true
        # (ii) whitespace-only variant -> true; (iii) extra hypothesis -> false; extra: other literal -> false
        blocks_l, info_l, invoc_l = base_blocks('L34B_', 'lit')
        blocks_a, info_a, invoc_a = base_blocks('L34DA_', 'id')
        blocks_b, _, invoc_b = base_blocks('L34DB_', 'id')
        extra = []
        exp = []

        def ws(s):
            s = s.replace(OLD_LIT, NEW_LIT)
            return s.replace(' ', '  ').replace('→', '→\n         ')

        def binlit(a, b):  # binder-literal variant (critic 1700 Soru 2; Surum 1.5f): only the binder literal differs
            return lambda s: s.replace(OLD_LIT, NEW_LIT).replace(a, b)
        std_variants = [('ws', ws, True, None),
                        ('hyp', lambda s: 'True → ' + s.replace(OLD_LIT, NEW_LIT), False, None),
                        ('lit', lambda s: s.replace(OLD_LIT, '31 / 10'), False, None)]
        variant_map = {
            'Goldbach.TheoremA_used': std_variants,
            'Statement.mainTheorem': std_variants,
            'Goldbach.Final.final_theoremA': std_variants + [
                ('binlit', binlit('4 * 10 ^ 18 ≤ X', '4 * 10 ^ 17 ≤ X'), False, '4 * 10 ^ 18 ≤ X')],
            'Goldbach.D1_used': [('binlit', binlit('5 / 7 ≤ T', '5 / 8 ≤ T'), False, '5 / 7 ≤ T')],
            'Statement.D1_BMOR': [('binlit', binlit('5 / 7 ≤ T', '5 / 8 ≤ T'), False, '5 / 7 ≤ T')],
        }
        for i, (kind, target, rel, short, nlit) in enumerate(F_ENTRIES):
            if target not in variant_map:
                continue
            text, _ = base_source(rel)
            ex = extract_decl(text, short)
            stmt = ex['type'] if kind == 'type' else ex['body']
            for tag, tr, want, needle in variant_map[target]:
                dn = 'L34DV_%s_%02d_%s' % (tag, i, short)
                extra.append(emit_base(ex, kind, dn, tr))
                exp.append({'kind': kind, 'target': target, 'base_def': full_name(ex, dn), 'variant': tag,
                            'expected_ok': want, 'needle': needle,
                            'needle_count': None if needle is None else stmt.count(needle)})
        # body-changed dependency (Surum 1.5f): the statement refers to `dep` by name -> f' true (documented gap);
        # the dependency itself compared with its base body -> false (why Statement/Hypotheses defs are f' entries)
        dep = ('namespace L34DD\ndef dep : ℕ := 2\ndef stmt : Prop := dep ≤ 5\ndef stmt_base : Prop := dep ≤ 5\n'
               'def dep_base : ℕ := 1\nend L34DD\n')
        depbody = [{'target': 'L34DD.stmt', 'base': 'L34DD.stmt_base', 'expected_ok': True},
                   {'target': 'L34DD.dep', 'base': 'L34DD.dep_base', 'expected_ok': False}]
        txt = CHECK_HEADER + body + '\n' + '\n'.join(blocks_l + blocks_a + blocks_b + extra) + '\n' + dep + '\n'
        for kind, target, fn in invoc_l:
            txt += '#l34_eqv %s %s %s\n' % (kind, target, fn)
        for (kind, _, fa), (_, _, fb) in zip(invoc_a, invoc_b):
            txt += '#l34_eqv value %s %s\n' % (fa, fb)
        for e in exp:
            txt += '#l34_eqv %s %s %s\n' % (e['kind'], e['target'], e['base_def'])
        for e in depbody:
            txt += '#l34_eqv value %s %s\n' % (e['target'], e['base'])
        meta['depbody'] = depbody
        meta['def_lists'] = {rel: {'expected': names, 'found': def_names_in(rel), 'equal': def_names_in(rel) == names}
                             for rel, (_, names) in DEF_LISTS.items()}
        txt += '\ntheorem L34DJ_hyp (h : True) : (1 : ℝ) ≤ Goldbach.C_A := by\n  unfold Goldbach.C_A; norm_num\n'
        txt += '\ntheorem L34DJ_rhs : (1 : ℝ) ≤ Goldbach.C_A_v13 := by\n  unfold Goldbach.C_A_v13; norm_num\n\n'
        txt += '#l34_jprime Goldbach.Cert.Sharp.C_le_C_A Goldbach.C_A\n'
        txt += '#l34_jprime L34DJ_hyp Goldbach.C_A\n#l34_jprime L34DJ_rhs Goldbach.C_A\n\n'
        txt += '#l34_type ' + ' '.join(INFO_TYPES) + '\n\n#l34_value ' + ' '.join(INFO_VALUES) + '\n'
        meta.update({'entries_lit': info_l, 'entries_id': info_a, 'variants': exp,
                     'idpairs': [[a[2], b[2]] for a, b in zip(invoc_a, invoc_b)]})
    elif mode in ('dry_ax_clean', 'dry_ax_sorry', 'dry_ax_axiom'):
        txt = 'import Mathlib\n\n' + body + '\n'
        txt += 'theorem l34d_good : (1 : ℕ) = 1 := rfl\n\n'
        if mode == 'dry_ax_sorry':
            txt += 'theorem l34d_bad_sorryAx : (1 : ℕ) = 2 := sorryAx ((1 : ℕ) = 2) false\n\n'
        if mode == 'dry_ax_axiom':
            txt += 'axiom l34d_bad_axiom : (1 : ℕ) = 2\n\ntheorem l34d_uses_ax : (1 : ℕ) = 2 := l34d_bad_axiom\n\n'
        txt += '#l34_axscan_here\n'
    elif mode == 'dry_pilot':
        # Surum 1.5f: the full axiom scan covers the Pilot modules (same header as the record's check file)
        txt = CHECK_HEADER + body + '\n#l34_axscan\n'
    else:
        raise SystemExit('unknown mode ' + mode)
    write(out_lean, txt)
    meta['check_sha256'] = sha(txt.encode('utf-8'))
    wjson(out_json, meta)
    print('L34_MKCHECK %s %s body %s' % (mode, meta['check_sha256'], meta['body_sha256']))


# ------------------------------------------------------------------ negative tests
def split_imports(text):
    return ''.join(l for l in text.splitlines(keepends=True) if not re.match(r'^import\s', l))


def cmd_mkneg(outdir):
    s_body = split_imports(read(os.path.join(LEAN, 'Goldbach', 'Statement.lean')))
    b_body = split_imports(read(os.path.join(LEAN, 'Goldbach', 'StatementBridge.lean')))
    header = 'import Mathlib\nimport Goldbach.Final\n'
    variants = {'P': [], 'N1': [(NEW_LIT, '31 / 10')], 'N2a': [('4 * 10 ^ 18 ≤ X', '4 * 10 ^ 17 ≤ X')],
                'N2b': [('BinaryGoldbachUpTo (4 * 10 ^ 18)', 'BinaryGoldbachUpTo (4 * 10 ^ 17)')]}
    expect = {'P': {}, 'N1': {NEW_LIT: 2}, 'N2a': {'4 * 10 ^ 18 ≤ X': 1},
              'N2b': {'BinaryGoldbachUpTo (4 * 10 ^ 18)': 1}}
    info = {}
    for v, reps in variants.items():
        s, counts = s_body, {}
        for a, b in reps:
            counts[a] = code_blank(s).count(a)
            s = s.replace(a, b)
        text = header + s + '\n' + b_body
        info[v] = {'replacements': counts, 'expected_replacements': expect[v], 'replacements_ok': counts == expect[v],
                   'region_first_line': len((header + s + '\n').splitlines()) + 1, 'n_lines': len(text.splitlines()),
                   'expect_compiles': v == 'P'}
        write(os.path.join(outdir, v + '.lean'), text)
    # CA311 / CA310: C_A (TheoremA.lean) and C_le_C_A (Compose.lean) copied mechanically into a temporary file;
    # the copy of C_A gets 311/100 (positive control) or 310/100; the copy of C_le_C_A refers to the copy of C_A.
    th = read(os.path.join(LEAN, 'Goldbach', 'TheoremA.lean'))
    co = read(os.path.join(LEAN, 'Goldbach', 'Cert', 'Compose.lean'))
    ca = extract_decl(th, 'C_A')
    cl = extract_decl(co, 'C_le_C_A')
    for v, lit in (('CA311', '311 / 100'), ('CA310', '310 / 100')):
        body_ca = ca['body'].replace(NEW_LIT, lit)
        n_lit = ca['body'].count(NEW_LIT)
        pre = 'import Goldbach.Cert.Compose\n\nnamespace L34Neg\nnoncomputable def C_A : %s :=%s\nend L34Neg\n\n' % (
            ca['type'], body_ca if body_ca.startswith('\n') else ' ' + body_ca)
        typ = cl['type'].replace('Goldbach.C_A', 'L34Neg.C_A')
        prf = cl['body'].replace('Goldbach.C_A', 'L34Neg.C_A')
        scope = [sc for sc in cl['scopes'] if sc[0] == 'ns']
        opens = [o for sc in cl['scopes'] for o in sc[2]]
        blk = '\n'.join(['namespace ' + sc[1] for sc in scope] + opens)
        region = len((pre + blk + '\n').splitlines()) + 1
        thm = 'theorem L34Neg_C_le_C_A : %s :=%s\n' % (typ, prf if prf.startswith('\n') else ' ' + prf)
        text = pre + blk + '\n' + thm + '\n'.join('end ' + sc[1] for sc in reversed(scope)) + '\n'
        info[v] = {'C_A_literal_count': n_lit, 'C_A_literal': lit, 'n_Goldbach_C_A_replaced':
                   cl['type'].count('Goldbach.C_A') + cl['body'].count('Goldbach.C_A'),
                   'replacements_ok': n_lit == 1 and cl['type'].count('Goldbach.C_A') == 1,
                   'region_first_line': region, 'n_lines': len(text.splitlines()), 'expect_compiles': v == 'CA311'}
        write(os.path.join(outdir, v + '.lean'), text)
    wjson(os.path.join(outdir, 'mkneg.json'), info)
    print('L34_MKNEG ' + json.dumps({k: v['replacements_ok'] for k, v in info.items()}))


# ------------------------------------------------------------------ parsing of check outputs
def parse_l34(text):
    r = {'eqv': [], 'jprime': {}, 'axioms': {}, 'axscan': None, 'axbad': [], 'axdecl': [], 'type': {}, 'value': {}}
    for line in text.splitlines():
        p = line.split('\t')
        if p[0] == 'L34_EQV':
            d = {'kind': p[1], 'target': p[2], 'base': p[3]}
            if len(p) >= 8:
                for f in p[4:]:
                    k, _, v = f.partition('=')
                    d[k] = (v == 'true')
            else:
                d['ok'] = False
                d['status'] = p[4] if len(p) > 4 else '?'
            r['eqv'].append(d)
        elif p[0] == 'L34_JPRIME':
            d = {}
            for f in p[2:]:
                k, _, v = f.partition('=')
                d[k] = v
            r['jprime'][p[1]] = d
        elif p[0] == 'L34_AXIOMS' and len(p) >= 3:
            r['axioms'][p[1]] = None if p[2] == 'MISSING' else [a.strip() for a in p[2].strip('[]').split(',') if a.strip()]
        elif p[0] == 'L34_AXSCAN' and len(p) >= 4:
            r['axscan'] = {'scanned': int(p[1]), 'bad': int(p[2]), 'axiom_decls': int(p[3]), 'pilot': None}
            for f in p[4:]:
                if f.startswith('pilot='):
                    r['axscan']['pilot'] = int(f[len('pilot='):])
        elif p[0] == 'L34_AXBAD':
            r['axbad'].append(p[1:])
        elif p[0] == 'L34_AXDECL':
            r['axdecl'].append(p[1:])
        elif p[0] == 'L34_TYPE' and len(p) >= 3:
            r['type'][p[1]] = p[-1]
        elif p[0] == 'L34_VALUE' and len(p) >= 3:
            r['value'][p[1]] = p[-1]
    return r


def jprime_ok(d):
    return bool(d) and d.get('ok') == 'true' and d.get('binders') == '0' and d.get('rhs_const') == 'true'


def axscan_ok(r, need_pilot=False):
    """need_pilot (Surum 1.5f): the scan must include constants of the Goldbach.Pilot.* modules (pilot > 0)."""
    a = r['axscan']
    ok = a is not None and a['scanned'] > 0 and a['bad'] == 0 and a['axiom_decls'] == 0 and not r['axbad'] \
        and not r['axdecl']
    return ok and (not need_pilot or (a.get('pilot') or 0) > 0)


def text_compare_info(base_text, new_text, lit):
    """information only (1.5c (f')(ii)): whitespace-collapsed text equality after the literal replacement."""
    def norm(s):
        return re.sub(r'\s+', ' ', s or '').strip()
    return norm((base_text or '').replace(OLD_LIT, NEW_LIT) if lit else base_text) == norm(new_text)


def parse_ip2_baseline(text):
    t, v = {}, {}
    for line in text.splitlines():
        p = line.split('\t')
        if p[0] == 'IP2_TYPE' and len(p) >= 4:
            t[p[1]] = p[3]
        elif p[0] == 'IP2_VALUE' and len(p) >= 3:
            v[p[1]] = p[2]
    return t, v


def neg_eval(outdir, outs):
    """outs: {variant: (exit, stdout text)}"""
    mk = rjson(os.path.join(outdir, 'mkneg.json')) or {}
    res, ok = {}, True
    for v, (ex, so) in outs.items():
        errs = [int(x) for x in re.findall(r':(\d+):\d+: error', so)]
        m = mk.get(v, {})
        exp_ok = m.get('expect_compiles')
        if exp_ok:
            good = ex == 0 and not errs and m.get('replacements_ok', False) and count_sorry(so) == 0
        else:
            good = (ex not in (0, None) and bool(errs) and min(errs) >= m.get('region_first_line', 10 ** 9)
                    and m.get('replacements_ok', False))
        res[v] = {'exit': ex, 'error_lines': errs, 'region_first_line': m.get('region_first_line'),
                  'expect_compiles': exp_ok, 'replacements': m.get('replacements', m.get('C_A_literal')), 'ok': good}
        ok = ok and good
    return ok, res


# ------------------------------------------------------------------ (b) source tree criterion (Surum 1.5f; critic 1700 C2)
def src_tree_at(lean_dir):
    """sha map of a code/lean tree (same scope as src_tree), keys 'code/lean/<rel>'."""
    out = {}
    for dp, dn, fn in os.walk(lean_dir):
        dn[:] = sorted(d for d in dn if d != '.lake')
        for f in sorted(fn):
            if f.endswith('.lean') or f.startswith('lakefile') or f in ('lean-toolchain', 'lake-manifest.json'):
                p = os.path.join(dp, f)
                out['code/lean/' + os.path.relpath(p, lean_dir).replace(os.sep, '/')] = sha_file(p)
    return out


ALIAS_RE = re.compile(r'^@\[deprecated (\S+) \(since := "2026-12-01"\)\] alias (\S+) := (\S+)$')


def b_source_tree(lean_dir, with_freeze=True):
    """(b): the tree at <lean_dir> against the Asama 2 base list. Changed set == B_SET, nothing added/removed; per-file
    rules on the comment-free text (rule R'): B_LIT literal only (22 / 5 -> 311 / 100, base count fixed), B_COMMENT_ONLY
    equal, B_TWO_STEP: Asama 2 end copy (sha = Asama 2 end list) + mechanical _v13 renaming + alias lines only.
    with_freeze: additionally the tree must equal SRC_FREEZE (both directions)."""
    import difflib
    base, endB = sha_list(A2_BASE_LIST), sha_list(A2_END_LIST)
    cur = src_tree_at(lean_dir)
    res = {'lean_dir': lean_dir.replace('\\', '/'), 'n_tree': len(cur), 'n_base': len(base)}
    if with_freeze:
        fz = sha_list(SRC_FREEZE)
        res['tree_equals_freeze'] = cur == fz
        res['freeze_list_sha256'] = sha_file(SRC_FREEZE)
    changed = sorted(k for k in cur if k in base and cur[k] != base[k])
    added = sorted(k for k in cur if k not in base)
    removed = sorted(k for k in base if k not in cur)
    res.update({'changed': changed, 'expected_changed': B_SET, 'added': added, 'removed': removed,
                'set_ok': changed == B_SET and not added and not removed,
                'unexpected_changed': sorted(set(changed) - set(B_SET)), 'missing_changed': sorted(set(B_SET) - set(changed))})

    def cur_text(rel):
        return read(os.path.join(lean_dir, rel[len('code/lean/'):]))
    per = {}
    for rel, k in B_LIT.items():
        btxt, src = base_source(rel)
        ro, rn = rule_Rprime(btxt), rule_Rprime(cur_text(rel))
        per[rel] = {'rule': 'literal_only', 'base_origin': src['origin'], 'base_sha_ok': src['sha_ok'],
                    'base_count_old_lit': ro.count(OLD_LIT), 'expected_count': k,
                    'ok': bool(src['sha_ok'] and ro.count(OLD_LIT) == k and rn == ro.replace(OLD_LIT, NEW_LIT))}
    for rel in B_COMMENT_ONLY:
        btxt, src = base_source(rel)
        ro, rn = rule_Rprime(btxt), rule_Rprime(cur_text(rel))
        per[rel] = {'rule': 'comment_only', 'base_origin': src['origin'], 'base_sha_ok': src['sha_ok'],
                    'stripped_sha_base': sha(ro.encode('utf-8')), 'stripped_sha_now': sha(rn.encode('utf-8')),
                    'ok': bool(src['sha_ok'] and ro == rn)}
    for rel in B_TWO_STEP:
        p_end = os.path.join(PREP1_PRE_EDIT, rel)
        etxt = read(p_end, '')
        end_ok = bool(etxt) and sha(etxt.encode('utf-8')) == endB.get(rel) and endB.get(rel) != base.get(rel)
        re_, rn = rule_Rprime(etxt), rule_Rprime(cur_text(rel))
        exp = renamed_expected(re_, rel)
        dl = list(difflib.unified_diff(exp.split('\n'), rn.split('\n'), lineterm='', n=0))
        add = [l[1:] for l in dl if l.startswith('+') and not l.startswith('+++') and l[1:].strip()]
        rem = [l[1:] for l in dl if l.startswith('-') and not l.startswith('---') and l[1:].strip()]
        got, alias_ok = set(), True
        for l in add:
            m = ALIAS_RE.match(l)
            if not m or m.group(1) != m.group(3):
                alias_ok = False
            else:
                got.add((m.group(2), m.group(3)))
        want = {(a, b) for a, b in RENAMES.get(rel, [])}
        per[rel] = {'rule': 'asama2_end_then_rename_alias', 'asama2_end_copy': p_end.replace('\\', '/'),
                    'asama2_end_sha_ok': end_ok, 'added_code_lines': add, 'removed_code_lines': rem,
                    'alias_set_ok': got == want, 'ok': bool(end_ok and not rem and alias_ok and got == want)}
    res['per_file'] = per
    res['rules_ok'] = all(v['ok'] for v in per.values()) and len(per) == len(B_SET)
    res['b_ok'] = bool(res['set_ok'] and res['rules_ok'] and (res.get('tree_equals_freeze', True)))
    return res


def cmd_bsrc(tree_root, out_json):
    r = b_source_tree(tree_root, with_freeze=os.path.exists(SRC_FREEZE))
    wjson(out_json, r)
    print('L34_BSRC b_ok=%s set_ok=%s rules_ok=%s freeze=%s' % (r['b_ok'], r['set_ok'], r['rules_ok'],
                                                                r.get('tree_equals_freeze')))
    sys.exit(0 if r['b_ok'] else 1)


def _copy_tree(dst_lean):
    import shutil
    for rel in src_tree_at(LEAN):
        q = os.path.join(dst_lean, rel[len('code/lean/'):])
        os.makedirs(os.path.dirname(q), exist_ok=True)
        shutil.copyfile(os.path.join(ROOT, rel), q)


def _final_synth(d, failing):
    """synthetic run folder for the `final` phase (C1): metrics of the three phases, verify files of the pre-metrics
    check, `final --pre`, then the post-metrics verify files, then `final`."""
    os.makedirs(d)
    for ph in ('build', 'lc', 'check'):
        ok = not (failing and ph == 'check')
        wjson(os.path.join(d, 'metrics_%s.json' % ph), {'phase': ph, 'criteria': {'x': ok}, 'all_criteria_true': ok})
    write(os.path.join(d, 'prereg.md'), 'synthetic prereg (dry test)\n')
    write(os.path.join(d, 'prereg_sha256.txt'), sha_file(os.path.join(d, 'prereg.md')) + '\n')
    seed = 'FAILED: phase lc rc=1 (synthetic earlier line, must be kept)\n'
    if failing:
        write(os.path.join(d, 'FAILED.txt'), seed)
    for kind in ('src', 'scripts'):
        wjson(os.path.join(d, 'verify_%s_final_pre_metrics.json' % kind), {'equal': True})
    py = sys.executable
    r1 = subprocess.run([py, '-B', os.path.abspath(__file__), 'final', '--run', d, '--pre'], capture_output=True, text=True)
    failed_after_pre = read(os.path.join(d, 'FAILED.txt'), None) if os.path.exists(os.path.join(d, 'FAILED.txt')) else None
    for kind in ('src', 'scripts'):
        wjson(os.path.join(d, 'verify_%s_final_post_metrics.json' % kind), {'equal': True})
    r2 = subprocess.run([py, '-B', os.path.abspath(__file__), 'final', '--run', d], capture_output=True, text=True)
    failed_end = read(os.path.join(d, 'FAILED.txt'), None) if os.path.exists(os.path.join(d, 'FAILED.txt')) else None
    m = rjson(os.path.join(d, 'metrics.json')) or {}
    mp = rjson(os.path.join(d, 'metrics_final_pre.json')) or {}
    res = {'pre_exit': r1.returncode, 'final_exit': r2.returncode, 'failed_after_pre': failed_after_pre,
           'failed_end': failed_end, 'metrics_all': m.get('all_criteria_true'), 'pre_all': mp.get('all_criteria_true'),
           'pre_file_present': bool(mp), 'stdout': (r1.stdout + r2.stdout).strip()[-400:], 'stderr': (r1.stderr + r2.stderr).strip()[-400:]}
    if failing:
        res['ok'] = bool(failed_after_pre == seed and failed_end is not None and failed_end.startswith(seed)
                         and 'check.x' in failed_end[len(seed):] and r2.returncode == 1 and m.get('all_criteria_true') is False
                         and mp)
    else:
        res['ok'] = bool(failed_after_pre is None and failed_end is None and m.get('all_criteria_true') is True
                         and r2.returncode == 0 and mp and mp.get('all_criteria_true') is False)
    return res


def cmd_drysynth(d, out_json):
    if os.path.exists(d):
        raise SystemExit('drysynth dir exists (no overwrite): ' + d)
    os.makedirs(d)
    res = {}
    # (b) on the real tree (freeze not yet taken in the dry phase: set + rules only)
    real = b_source_tree(LEAN, with_freeze=False)
    res['b_real_tree'] = {'b_ok': real['b_ok'], 'set_ok': real['set_ok'], 'rules_ok': real['rules_ok'],
                          'failed_files': sorted(k for k, v in real['per_file'].items() if not v['ok']),
                          'unexpected_changed': real['unexpected_changed'], 'missing_changed': real['missing_changed'],
                          'expected': True, 'ok': real['b_ok'] is True}
    wjson(os.path.join(d, 'b_real_tree.json'), real)
    # (b) synthetic tree 1: body of Hypotheses.D2_BW changed (dependency body changed; f' is name-level) -> false
    m1 = os.path.join(d, 'tree_mut_depbody', 'code', 'lean')
    _copy_tree(m1)
    hp = os.path.join(m1, 'Goldbach', 'Hypotheses.lean')
    t = read(hp)
    n_code = code_blank(t).count('377417 / 100000')
    write(hp, t.replace('377417 / 100000', '377418 / 100000'))
    r1 = b_source_tree(m1, with_freeze=False)
    hyp = r1['per_file'].get(_G + 'Hypotheses.lean', {})
    res['b_mut_depbody'] = {'replacements_in_code': n_code, 'b_ok': r1['b_ok'], 'set_ok': r1['set_ok'],
                            'hypotheses_rule_ok': hyp.get('ok'), 'expected': False,
                            'ok': n_code == 1 and r1['b_ok'] is False and r1['set_ok'] is True and hyp.get('ok') is False}
    wjson(os.path.join(d, 'b_mut_depbody.json'), r1)
    # (b) synthetic tree 2: comment-only change in a file outside the pre-registered set -> false (set criterion)
    m2 = os.path.join(d, 'tree_mut_outside', 'code', 'lean')
    _copy_tree(m2)
    sp = os.path.join(m2, 'Goldbach', 'StatementBridge.lean')
    write(sp, read(sp) + '\n-- synthetic comment (dry test)\n')
    r2 = b_source_tree(m2, with_freeze=False)
    res['b_mut_outside_comment'] = {'b_ok': r2['b_ok'], 'set_ok': r2['set_ok'], 'unexpected_changed': r2['unexpected_changed'],
                                    'expected': False, 'ok': r2['b_ok'] is False and r2['set_ok'] is False
                                    and r2['unexpected_changed'] == [_G + 'StatementBridge.lean']}
    wjson(os.path.join(d, 'b_mut_outside.json'), r2)
    # final (C1)
    res['final_pass'] = _final_synth(os.path.join(d, 'final_pass'), False)
    res['final_fail'] = _final_synth(os.path.join(d, 'final_fail'), True)
    res['all_ok'] = all(v['ok'] for v in res.values())
    wjson(out_json, res)
    print('L34_DRYSYNTH ' + json.dumps({k: v['ok'] for k, v in res.items() if isinstance(v, dict)}) + ' all_ok=%s' % res['all_ok'])
    sys.exit(0 if res['all_ok'] else 1)


# ------------------------------------------------------------------ dry tests
def cmd_drytok(out_json):
    res, ok_all = {}, True
    cases = {  # d'(i), Surum 1.5b: the four pre-registered cases (+ extras)
        'code_sorry': ('theorem t : 1 = 1 := by\n  sorry\n', False),
        'nested_comment_sorry': ('/- outer /- inner sorry -/ still comment sorry -/\ntheorem t : 1 = 1 := rfl\n', True),
        'string_sorry': ('def s : String := "sorry -- /- not a comment"\ntheorem t : 1 = 1 := rfl\n', True),
        'extra_docstring_sorry': ('/-- no `sorry` here -/\ntheorem t : 1 = 1 := rfl\n', True),
        'extra_axiom_decl': ('/-- doc -/ axiom foo : False\n', False),
        'extra_native_decide': ('example : 2 + 2 = 4 := by native_decide\n', False),
    }
    for k, (txt, expect) in cases.items():
        got = len(token_hits(txt)) == 0
        res['tok_' + k] = {'expected_pass': expect, 'got_pass': got, 'ok': got == expect}
        ok_all = ok_all and got == expect
    neg = {}
    neg['sorry_count_backtick'] = count_sorry('f.lean:7:8: warning: declaration uses `sorry`\n') == 1
    neg['sorry_count_straight'] = count_sorry("w: declaration uses 'sorry'\n") == 1
    neg['sorry_count_none'] = count_sorry('Build completed successfully\n') == 0
    neg['errors_lean_pos'] = count_errors('X.lean:3:4: error: unknown\n') == 1
    neg['errors_lake'] = count_errors('error: build failed\n') == 1
    neg['errors_none_module_name'] = count_errors('✔ [10/20] Built Goldbach.ErrorBound\nBuild completed successfully\n') == 0
    neg['jprime_parse_ok'] = jprime_ok({'binders': '0', 'le': 'true', 'rhs_const': 'true', 'ok': 'true'})
    neg['jprime_parse_binders'] = not jprime_ok({'binders': '1', 'le': 'true', 'rhs_const': 'true', 'ok': 'false'})
    neg['axscan_parse_bad'] = not axscan_ok(parse_l34('L34_AXBAD\tx\t[sorryAx]\nL34_AXSCAN\t5\t1\t0\tinclude_this_file=true\n'))
    neg['axscan_parse_clean'] = axscan_ok(parse_l34('L34_AXSCAN\t5\t0\t0\tinclude_this_file=false\n'))
    neg['axscan_parse_missing'] = not axscan_ok(parse_l34(''))
    neg['eqv_parse_missing'] = parse_l34('L34_EQV\ttype\ta\tb\tMISSING\n')['eqv'][0]['ok'] is False
    res['metric_functions'] = neg
    ok_all = ok_all and all(neg.values())
    # (i) taban-taban with the REAL Asama 2 baseline output (text, information comparison of 1.5c (f')(ii)):
    bt, bv = parse_ip2_baseline(read(A2_BASELINE_CHECK))
    tt = {n: text_compare_info(bt.get(n), bt.get(n), False) for n in bt}
    tv = {n: text_compare_info(bv.get(n), bv.get(n), False) for n in bv}
    res['baseline_text_self'] = {'n_types': len(tt), 'n_values': len(tv),
                                 'all_true': bool(tt) and bool(tv) and all(tt.values()) and all(tv.values())}
    ok_all = ok_all and res['baseline_text_self']['all_true']
    # (ii) whitespace-only change of the real baseline text -> info comparison true; extra hypothesis -> false
    v0 = bv.get('Goldbach.TheoremA_used')
    res['baseline_text_ws'] = text_compare_info(v0, '  ' + (v0 or '').replace(' ', '   ') + ' ', False)
    res['baseline_text_hyp'] = not text_compare_info(v0, 'True → ' + (v0 or ''), False)
    ok_all = ok_all and res['baseline_text_ws'] and res['baseline_text_hyp']
    # extraction of every base entry succeeds, literal counts as pre-registered, base sha ok
    _, info, _ = base_blocks('L34B_', 'lit')
    res['extraction'] = [{'target': e['target'], 'origin': e['source']['origin'], 'sha_ok': e['source']['sha_ok'],
                          'old_literal_count': e['old_literal_count'], 'literal_count_ok': e['literal_count_ok']}
                         for e in info]
    ok_all = ok_all and all(e['sha_ok'] and e['literal_count_ok'] for e in res['extraction'])
    res['all_ok'] = ok_all
    wjson(out_json, res)
    print('L34_DRYTOK all_ok=%s' % ok_all)
    sys.exit(0 if ok_all else 1)


def cmd_drylean(d, tok_json, lake_sorry_out, out_txt, out_json):
    tok = rjson(tok_json)
    res = {}
    # dry_eqv
    eq = parse_l34(read(os.path.join(d, 'dry_eqv.out'), ''))
    meta = rjson(os.path.join(d, 'dry_eqv.json')) or {}
    by = {(e['target'], e['base']): e for e in eq['eqv']}
    real = [by.get((t, b)) for (_, t, b) in [(e['kind'], e['target'], e['base_def']) for e in meta.get('entries_lit', [])]]
    res['i_real_literal_all_true'] = bool(real) and all(r is not None and r.get('ok') for r in real)
    ids = [by.get((a, b)) for a, b in meta.get('idpairs', [])]
    res['i_taban_taban_all_true'] = bool(ids) and all(r is not None and r.get('ok') for r in ids)
    var = {}
    for v in meta.get('variants', []):
        r = by.get((v['target'], v['base_def']))
        got = bool(r is not None and r.get('ok'))
        var['%s:%s' % (v['variant'], v['target'])] = {'expected_ok': v['expected_ok'], 'got_ok': got,
                                                      'ok': got == v['expected_ok']}
    res['variants'] = var
    res['ii_whitespace_true'] = any(k.startswith('ws:') for k in var) and all(
        x['ok'] for k, x in var.items() if k.startswith('ws:'))
    res['iii_extra_hypothesis_false'] = any(k.startswith('hyp:') for k in var) and all(
        x['ok'] for k, x in var.items() if k.startswith('hyp:'))
    res['extra_other_literal_false'] = all(x['ok'] for k, x in var.items() if k.startswith('lit:'))
    # Surum 1.5f: binder-literal variants (needle present exactly once in the base statement) -> false
    bl = [v for v in meta.get('variants', []) if v['variant'] == 'binlit']
    res['binder_literal'] = {'%s' % v['target']: {'needle': v['needle'], 'needle_count': v['needle_count'],
                                                  'got_ok': var['binlit:%s' % v['target']]['got_ok']} for v in bl}
    res['binder_literal_false'] = len(bl) == 3 and all(
        v['needle_count'] == 1 and var['binlit:%s' % v['target']]['ok'] for v in bl)
    # Surum 1.5f: body-changed dependency -> statement f' true (name-level gap), dependency f' false
    dbs = []
    for e in meta.get('depbody', []):
        r = by.get((e['target'], e['base']))
        got = bool(r is not None and r.get('ok'))
        dbs.append({'target': e['target'], 'expected_ok': e['expected_ok'], 'got_ok': got, 'ok': got == e['expected_ok']})
    res['depbody'] = dbs
    res['depbody_ok'] = len(dbs) == 2 and all(x['ok'] for x in dbs)
    dl = meta.get('def_lists') or {}
    res['def_lists'] = dl
    res['def_lists_equal'] = len(dl) == len(DEF_LISTS) and all(v.get('equal') for v in dl.values())
    jp = eq['jprime']
    res['j_real_true'] = jprime_ok(jp.get('Goldbach.Cert.Sharp.C_le_C_A'))
    res['j_hyp_false'] = 'L34DJ_hyp' in jp and not jprime_ok(jp.get('L34DJ_hyp'))
    res['j_rhs_false'] = 'L34DJ_rhs' in jp and not jprime_ok(jp.get('L34DJ_rhs'))
    res['n_eqv_lines'] = len(eq['eqv'])
    # d'(ii) axscan
    ax = {}
    for k, want in (('dry_ax_clean', True), ('dry_ax_sorry', False), ('dry_ax_axiom', False)):
        r = parse_l34(read(os.path.join(d, k + '.out'), ''))
        got = axscan_ok(r)
        ax[k] = {'expected_pass': want, 'got_pass': got, 'ok': got == want, 'axscan': r['axscan'], 'axbad': r['axbad'],
                 'axdecl': r['axdecl']}
    res['d2_axscan'] = ax
    # Surum 1.5f: full scan with the Pilot modules imported (same header as the record) -> standard, pilot > 0
    rp = parse_l34(read(os.path.join(d, 'dry_pilot.out'), ''))
    res['pilot_axscan'] = {'axscan': rp['axscan'], 'axbad': rp['axbad'], 'axdecl': rp['axdecl'],
                           'ok': axscan_ok(rp, need_pilot=True)}
    syn = rjson(os.path.join(d, 'drysynth.json')) or {}
    res['drysynth'] = syn
    # (iv) lake build of a module that deliberately contains sorry -> count 1 (both quote forms)
    so = read(lake_sorry_out, '')
    res['iv_lake_sorry'] = {'count_both_forms': count_sorry(so), 'straight': so.count("declaration uses 'sorry'"),
                            'backtick': so.count('declaration uses `sorry`'), 'ok': count_sorry(so) == 1}
    items = {
        '1.5d (i) taban-taban (gercek Asama 2 tabani; Expr.eqv + metin bilgi; NOT critic 1700 K1: ayni metin ayni dosyada '
        'iki kez -> neredeyse totolojik; asil sinama asagidaki "gercek karsilastirma")': res['i_taban_taban_all_true']
        and tok['baseline_text_self']['all_true'],
        '1.5d (i) ek: gercek karsilastirma (taban + literal -> guncel ortam) hepsi true': res['i_real_literal_all_true'],
        "1.5d (ii) yalniz bosluk farki -> f' true": res['ii_whitespace_true'] and tok['baseline_text_ws'],
        '1.5d (iii) fazladan hipotez -> false': res['iii_extra_hypothesis_false'] and tok['baseline_text_hyp'],
        '1.5d (iv) lake build, bilerek sorry iceren modul -> sayim 1 (iki tirnak bicimi)': res['iv_lake_sorry']['ok'],
        "1.5b d'(i) kod icinde sorry -> false": tok['tok_code_sorry']['ok'],
        "1.5b d'(i) ic ice yorumda sorry -> true": tok['tok_nested_comment_sorry']['ok'],
        "1.5b d'(i) dize icinde sorry -> true": tok['tok_string_sorry']['ok'],
        "1.5b d'(ii) sorryAx kullanan bildirim -> false": ax['dry_ax_sorry']['ok'],
    }
    extras = {
        "ek: j' gercek C_le_C_A -> true": res['j_real_true'],
        "ek: j' hipotezli bildirim -> false": res['j_hyp_false'],
        "ek: j' sag taraf C_A_v13 -> false": res['j_rhs_false'],
        'ek: baska literal (31/10) -> false': res['extra_other_literal_false'],
        "ek: d'(ii) temiz -> true": ax['dry_ax_clean']['ok'],
        "ek: d'(ii) axiom bildirimi -> false": ax['dry_ax_axiom']['ok'],
        'ek: python olcut fonksiyonlari ve d\'(i) ek durumlar': tok['all_ok'],
        "1.5f: final sentetik, gecen kosu -> FAILED.txt yok, --pre FAILED yazmaz, metrics.json true":
        bool(syn.get('final_pass', {}).get('ok')),
        "1.5f: final sentetik, bozuk kosu -> FAILED.txt ekleme kipinde (eski satir korunur), metrics.json false":
        bool(syn.get('final_fail', {}).get('ok')),
        "1.5f: baglayici-literal varyantlari (D1_used, Statement.D1_BMOR 5/7->5/8; final_theoremA 4*10^18->4*10^17) -> false":
        res['binder_literal_false'],
        "1.5f: govdesi degismis bagimlilik -> ifade f' true (ad-duzeyi bosluk), bagimliligin kendi f'si false":
        res['depbody_ok'],
        "1.5f: govdesi degismis bagimlilik (sentetik agac, Hypotheses D2_BW) -> (b) false":
        bool(syn.get('b_mut_depbody', {}).get('ok')),
        "1.5f: kume disi dosyada yalniz yorum degisikligi (sentetik agac) -> (b) false":
        bool(syn.get('b_mut_outside_comment', {}).get('ok')),
        "1.5f: (b) gercek kaynak agacina karsi -> true": bool(syn.get('b_real_tree', {}).get('ok')),
        "1.5f: Pilot axscan (import Goldbach + Goldbach.Pilot.*) -> standart, pilot > 0": res['pilot_axscan']['ok'],
        "1.5f: Statement/Hypotheses def listesi mekanik bulunanla ayni": res['def_lists_equal'],
    }
    # extra: negative-test mechanism on the current tree (same files and evaluation as the record)
    negdir = os.path.join(d, 'neg')
    if os.path.exists(os.path.join(negdir, 'mkneg.json')):
        cl = calls(os.path.join(d, 'neg_calls.txt'))
        outs = {v: (cl.get('neg_' + v, {}).get('exit'), read(os.path.join(d, 'neg_%s.out' % v), ''))
                for v in ['P', 'N1', 'N2a', 'N2b', 'CA311', 'CA310']}
        nok, nres = neg_eval(negdir, outs)
        res['negative_tests'] = nres
        extras['ek: negatif testler P/CA311 derlenir; N1, N2a, N2b, CA310 derlenmez (hata bolgede)'] = nok
    allok = all(items.values()) and all(extras.values())
    out = {'items': items, 'extras': extras, 'detail': res, 'all_ok': allok}
    wjson(out_json, out)
    lines = ['faz5_L34 kuru sinama (definitions.md Surum 1.5d dort madde + Surum 1.5b dort d\' sinamasi)', '']
    for k, v in items.items():
        lines.append('%s: %s' % (k, 'GECTI' if v else 'KALDI'))
    lines.append('')
    for k, v in extras.items():
        lines.append('%s: %s' % (k, 'GECTI' if v else 'KALDI'))
    lines.append('')
    lines.append('variants: ' + json.dumps(var, ensure_ascii=False))
    lines.append('iv lake sorry: ' + json.dumps(res['iv_lake_sorry']))
    lines.append('baglayici-literal: ' + json.dumps(res['binder_literal'], ensure_ascii=False))
    lines.append('govdesi degismis bagimlilik (f\'): ' + json.dumps(res['depbody']))
    lines.append('Pilot axscan: ' + json.dumps({k: res['pilot_axscan'][k] for k in ('axscan', 'ok')}))
    lines.append('drysynth: ' + json.dumps({k: (v.get('ok') if isinstance(v, dict) else v) for k, v in syn.items()}))
    if 'negative_tests' in res:
        lines.append('negatif testler: ' + json.dumps({k: {'exit': v['exit'], 'errors': v['error_lines'],
                                                            'region': v['region_first_line'], 'ok': v['ok']}
                                                        for k, v in res['negative_tests'].items()}))
    lines.append('HEPSI: %s' % allok)
    write(out_txt, '\n'.join(lines) + '\n')
    print('L34_DRYLEAN all_ok=%s' % allok)
    sys.exit(0 if allok else 1)


# ------------------------------------------------------------------ olean lists, provenance
def cmd_olean(out_list):
    rows = []
    for dp, dn, fn in os.walk(BUILD_DIR):
        dn.sort()
        for f in sorted(fn):
            if f.endswith('.olean'):
                p = os.path.join(dp, f)
                rows.append('%s *%s' % (sha_file(p), os.path.relpath(p, BUILD_DIR).replace(os.sep, '/')))
    write(out_list, '\n'.join(sorted(rows, key=lambda r: r[66:])) + '\n')
    print('L34_OLEAN n=%d list_sha256=%s' % (len(rows), sha_file(out_list)))


def mathlib_list_sha():
    rows = []
    base = os.path.join(PKG_DIR, 'mathlib')
    for dp, dn, fn in os.walk(os.path.join(base, '.lake', 'build')):
        dn.sort()
        for f in sorted(fn):
            if f.endswith('.olean'):
                p = os.path.join(dp, f)
                rows.append((os.path.relpath(p, base).replace('\\', '/'), sha_file(p)))
    lst = ''.join('%s  %s\n' % (h, r) for r, h in sorted(rows))
    return len(rows), sha(lst.encode('utf-8'))


# ------------------------------------------------------------------ metrics
def calls(p):
    c = {}
    for line in read(p, '').splitlines():
        t = line.split()
        if len(t) >= 3:
            c[t[0]] = {'exit': int(t[1]), 'seconds': int(t[2]), 'stderr_bytes': int(t[3]) if len(t) > 3 else None}
    return c


def verify_flags(run, labels):
    out = {}
    for kind in ('src', 'scripts'):
        for lab in labels:
            j = rjson(os.path.join(run, 'verify_%s_%s.json' % (kind, lab)))
            out['%s_%s' % (kind, lab)] = bool(j and j.get('equal'))
    return out


def metrics_build(run, big):
    M, crit = {'phase': 'build'}, {}
    order = [l.strip() for l in read(os.path.join(run, 'build_order.txt'), '').splitlines() if l.strip()]
    outside = [l.strip() for l in read(os.path.join(run, 'outside_order.txt'), '').splitlines() if l.strip()]
    full = read(os.path.join(big, 'build_log_full.txt'), '')
    mods = set(order) | set(outside)
    lines, status, first, built_count, blocks, per_call = parse_log(full, mods)
    S_all = mods | {'Goldbach'}
    moved = read(os.path.join(run, 'moved_build.txt'), '')
    crit['a_clean_start'] = 'build_dir_after_move: absent' in moved and 'moved_files:' in moved
    not_built = sorted(m for m in S_all if built_count.get(m, 0) != 1)
    first_not_built = sorted(m for m in S_all if first.get(m, ('none',))[0] != 'Built')
    built_outside = sorted(t for t in {s[3].split(':')[0] for s in status if s[2] == 'Built'} if t not in S_all)
    other = [c for c in per_call if c['built'] != ([c['call']] if c['call'] != 'Goldbach(root)' else ['Goldbach'])]
    verbs = {}
    for s in status:
        verbs[s[2]] = verbs.get(s[2], 0) + 1
    M['b_built'] = {'n_closure': len(order), 'n_outside': len(outside), 'n_expected_with_root': len(S_all),
                    'modules_not_built_exactly_once': not_built, 'modules_first_status_not_built': first_not_built,
                    'built_targets_outside_expected': built_outside, 'calls_building_other_than_target': other,
                    'n_calls': len(per_call), 'status_verbs': verbs}
    crit['b_all_built_first_status_Built'] = (not not_built and not first_not_built and not built_outside and not other
                                              and len(per_call) == len(S_all))
    cl = calls(os.path.join(run, 'calls.txt'))
    M['c_exit_codes'] = {'n_calls_recorded': len(cl), 'nonzero': {k: v for k, v in cl.items() if v['exit'] != 0},
                         'root_exit': cl.get('ROOT', {}).get('exit'),
                         'outside_exits': {m: cl.get(m, {}).get('exit') for m in outside}}
    crit['c_closure_and_root_exit0'] = (cl.get('ROOT', {}).get('exit') == 0 and all(
        cl.get(m, {}).get('exit') == 0 for m in order))
    crit['c_outside_closure_built'] = all(cl.get(m, {}).get('exit') == 0 for m in outside)
    M['d_error_lines'] = count_errors(full)
    M['e_sorry_warnings_both_forms'] = count_sorry(full)
    crit['d_no_errors'] = M['d_error_lines'] == 0
    crit['e_no_sorry'] = M['e_sorry_warnings_both_forms'] == 0
    pk = read(os.path.join(run, 'packages_newer.txt'), '')
    m = re.search(r'newer_files: (\d+)', pk)
    M['j_packages_newer_files'] = None if m is None else int(m.group(1))
    nb = [s for s in status if s[2] == 'Built' and not s[3].startswith('Goldbach')]
    M['j_non_goldbach_built'] = len(nb)
    n_ml, ml_sha = mathlib_list_sha()
    M['j_mathlib'] = {'n_olean': n_ml, 'list_sha256': ml_sha, 'expected_list_sha256': MATHLIB_LIST_SHA}
    crit['j_packages_untouched'] = M['j_packages_newer_files'] == 0 and not nb and ml_sha == MATHLIB_LIST_SHA
    cs = read(os.path.join(run, 'cache_state.txt'), '')
    M['info_cache_state'] = cs.strip().splitlines()  # kayit (bilgi); olcut: her modulun ilk durumu Built (b)
    mv = rjson(os.path.join(run, 'olean_build_end.json')) or {}
    M['olean_build_end'] = mv
    vf = verify_flags(run, ['build_start', 'build_end'])
    M['verify'] = vf
    crit['m_sources_frozen'] = vf.get('src_build_start') and vf.get('src_build_end')
    crit['m_scripts_frozen'] = vf.get('scripts_build_start') and vf.get('scripts_build_end')
    pok, pre = prereg_check(run)
    M['prereg'] = pre
    crit['a0_prereg'] = pok
    M['build_seconds'] = int(read(os.path.join(run, 'build_seconds.txt'), '0').strip() or 0)
    mem = rjson(os.path.join(run, 'peak_memory_build.csv.summary.json'))
    M['memory'] = mem
    M['criteria'] = {k: bool(v) for k, v in crit.items()}
    M['all_criteria_true'] = all(M['criteria'].values())
    return M


def metrics_lc(run, big):
    M, crit = {'phase': 'lc'}, {}
    lst = [l.strip() for l in read(os.path.join(run, 'lc_module_list.txt'), '').splitlines() if l.strip()]
    rows = {}
    for line in read(os.path.join(run, 'lc_calls.txt'), '').splitlines():
        t = line.split()
        if len(t) >= 5:
            rows[t[1]] = {'exit': int(t[2]), 'seconds': int(t[3]), 'stderr_bytes': int(t[4])}
    so = read(os.path.join(run, 'lc_stdout_all.txt'), '')
    blocks = {}
    cur = None
    for line in so.splitlines():
        m = re.match(r'^### k=\d+ (\S+) exit=', line)
        if m:
            cur = m.group(1)
            blocks[cur] = []
        elif cur:
            blocks[cur].append(line)
    bad = []
    for m in lst:
        r = rows.get(m)
        out = '\n'.join(blocks.get(m, []))
        if m == 'Goldbach':
            good = r is not None and r['exit'] == 0 and r['stderr_bytes'] == 0 and 'M8B_ROOT_OK Goldbach' in out
        else:
            good = r is not None and r['exit'] == 0 and r['stderr_bytes'] == 0 and ('replaying ' + m) in out
        if not good:
            bad.append(m)
    M['n_modules'] = len(lst)
    M['n_ok'] = len(lst) - len(bad)
    M['failed'] = bad
    crit['g_leanchecker_all'] = bool(lst) and not bad and lst[-1] == 'Goldbach'
    o_b = read(os.path.join(run, 'olean_build_end.txt'), None) if os.path.exists(os.path.join(run, 'olean_build_end.txt')) else None
    o_s = read(os.path.join(run, 'olean_lc_start.txt'), '')
    o_e = read(os.path.join(run, 'olean_lc_end.txt'), '')
    M['olean_equal'] = {'build_end_eq_lc_start': o_b is not None and o_b == o_s and bool(o_s.strip()),
                        'lc_start_eq_lc_end': o_s == o_e and bool(o_s.strip())}
    crit['g_olean_unchanged'] = all(M['olean_equal'].values())
    vf = verify_flags(run, ['lc_start', 'lc_end'])
    M['verify'] = vf
    crit['m_sources_frozen'] = vf.get('src_lc_start') and vf.get('src_lc_end')
    crit['m_scripts_frozen'] = vf.get('scripts_lc_start') and vf.get('scripts_lc_end')
    M['memory'] = rjson(os.path.join(run, 'peak_memory_lc.csv.summary.json'))
    M['criteria'] = {k: bool(v) for k, v in crit.items()}
    M['all_criteria_true'] = all(M['criteria'].values())
    return M


def metrics_check(run, big):
    M, crit = {'phase': 'check'}, {}
    out = os.path.join(big, 'out')
    cl = calls(os.path.join(run, 'check_calls.txt'))
    M['calls'] = cl
    chk = read(os.path.join(out, 'check.out'), '')
    r = parse_l34(chk)
    meta = rjson(os.path.join(big, 'check.json')) or {}
    # (f') Expr.eqv
    by = {(e['target'], e['base']): e for e in r['eqv']}
    fdet, fok = {}, True
    for e in meta.get('entries', []):
        x = by.get((e['target'], e['base_def']))
        good = bool(x and x.get('ok')) and e['literal_count_ok'] and e['source']['sha_ok']
        fdet[e['kind'] + ':' + e['target']] = {'eqv_ok': bool(x and x.get('ok')), 'literal_count_ok': e['literal_count_ok'],
                                               'base_sha_ok': e['source']['sha_ok'], 'origin': e['source']['origin']}
        fok = fok and good
    dl = meta.get('def_lists') or {}
    M['f_prime_def_lists'] = dl
    crit['f_prime_expr_eqv'] = (bool(meta.get('entries')) and len(meta['entries']) == len(F_ENTRIES) and fok
                                and len(dl) == len(DEF_LISTS) and all(v.get('equal') for v in dl.values()))
    M['f_prime'] = fdet
    # (b) source tree criterion (Surum 1.5f; critic 1700 C2)
    b = b_source_tree(LEAN, with_freeze=True)
    M['b_source_tree'] = b
    crit['b_source_tree'] = b['b_ok']
    # information: whitespace-collapsed text vs Asama 2 baseline
    bt, bv = parse_ip2_baseline(read(A2_BASELINE_CHECK))
    M['info_text_compare'] = {
        'types': {n: text_compare_info(bt.get(n), r['type'].get(n), True) for n in INFO_TYPES if n in bt},
        'values': {n: text_compare_info(bv.get(n), r['value'].get(n), True) for n in INFO_VALUES if n in bv}}
    # (j')
    jp = r['jprime'].get('Goldbach.Cert.Sharp.C_le_C_A')
    M['j_prime'] = jp
    # (e) axioms
    M['axioms'] = {n: (r['axioms'].get(n) if r['axioms'].get(n) is not None else 'MISSING') for n in E_NAMES}
    crit['e_named_axioms'] = all(r['axioms'].get(n) is not None and set(r['axioms'][n]) <= STD for n in E_NAMES)
    crit['e_main_theorems_axioms'] = all(r['axioms'].get(n) is not None and set(r['axioms'][n]) <= STD
                                         for n in MAIN_THEOREMS)
    # full scan (no sorryAx anywhere in Goldbach.*) + d'(ii)
    M['axscan'] = {'summary': r['axscan'], 'bad': r['axbad'][:50], 'axiom_decls': r['axdecl'][:50]}
    crit['l_full_axiom_scan'] = axscan_ok(r, need_pilot=True)
    # d'(i) token scan
    thits = {}
    for p in lean_files(LEAN):
        h = token_hits(read(p))
        if h:
            thits[os.path.relpath(p, LEAN).replace(os.sep, '/')] = h
    M['d_prime_i_token_hits'] = thits
    M['d_prime_i_n_files'] = len(lean_files(LEAN))
    crit['d_prime'] = (not thits and crit['l_full_axiom_scan'] and cl.get('check', {}).get('exit') == 0
                       and count_sorry(chk) == 0 and count_errors(chk) == 0)
    # (h) generator rerun and block sha
    cm = rjson(os.path.join(run, 'cert', 'cert_metrics.json')) or {}
    comp = read(os.path.join(LEAN, 'Goldbach', 'Cert', 'Compose.lean'))
    box = read(os.path.join(LEAN, 'Goldbach', 'Cert', 'BoxLemmaU.lean'))
    blk = iplus_extract_block(comp)
    gen = read(os.path.join(run, 'cert', 'compose_iplus_block.lean.txt'), '')
    m1 = re.search(r'noncomputable def A0I : ℝ := (\d+) / (\d+)', box)
    m2 = re.search(r'theorem C_le_C_I [\s\S]*?Nterm ≤ \((\d+) / (\d+) : ℝ\) := by', comp)
    h = {'A0I_generator': cm.get('A0I'), 'A0I_lean': str(F(int(m1.group(1)), int(m1.group(2)))) if m1 else None,
         'R_new_generator': cm.get('R_new'), 'R_lean': str(F(int(m2.group(1)), int(m2.group(2)))) if m2 else None,
         'current_equals_generated': cm.get('current_equals_generated'),
         'block_sha256_file': sha(blk.encode('utf-8')) if blk else None,
         'block_sha256_generator': cm.get('compose_block_sha256'),
         'generator_block_file_sha256': sha(gen.encode('utf-8')) if gen else None,
         'cert_exit': cl.get('cert', {}).get('exit')}
    M['h_values'] = h
    crit['h_values'] = (h['A0I_generator'] == '326443/100000' == h['A0I_lean']
                        and h['R_new_generator'] == '776861545863/250000000000' == h['R_lean']
                        and h['current_equals_generated'] is True and h['block_sha256_file'] is not None
                        and h['block_sha256_file'] == h['block_sha256_generator'] == h['generator_block_file_sha256']
                        and h['cert_exit'] == 0)
    R = F('776861545863/250000000000')
    crit['j_prime_C_le_C_A'] = (jprime_ok(jp) and r['axioms'].get('Goldbach.Cert.Sharp.C_le_C_A') is not None
                                and set(r['axioms']['Goldbach.Cert.Sharp.C_le_C_A']) <= STD and R <= F(311, 100))
    M['C_le_C_A_margin'] = {'R': str(R), 'margin_311_100_minus_R': str(F(311, 100) - R),
                            'margin_decimal': float(F(311, 100) - R)}
    # (i) negative tests
    outs = {}
    for v in ['P', 'N1', 'N2a', 'N2b', 'CA311', 'CA310']:
        outs[v] = (cl.get('neg_' + v, {}).get('exit'), read(os.path.join(out, 'neg_%s.out' % v), ''))
    nok, nres = neg_eval(os.path.join(big, 'neg'), outs)
    M['negative_tests'] = nres
    crit['i_negative_tests'] = nok
    # olean unchanged
    o_b = read(os.path.join(run, 'olean_build_end.txt'), '')
    o_s = read(os.path.join(run, 'olean_check_start.txt'), '')
    o_e = read(os.path.join(run, 'olean_check_end.txt'), '')
    M['olean_equal'] = {'build_end_eq_check_start': o_b == o_s and bool(o_s.strip()),
                        'check_start_eq_check_end': o_s == o_e and bool(o_s.strip())}
    crit['g_olean_unchanged'] = all(M['olean_equal'].values())
    vf = verify_flags(run, ['check_start', 'check_end'])
    M['verify'] = vf
    crit['m_sources_frozen'] = vf.get('src_check_start') and vf.get('src_check_end')
    crit['m_scripts_frozen'] = vf.get('scripts_check_start') and vf.get('scripts_check_end')
    M['criteria'] = {k: bool(v) for k, v in crit.items()}
    M['all_criteria_true'] = all(M['criteria'].values())
    return M


def cmd_metrics(argv):
    ap = argparse.ArgumentParser()
    ap.add_argument('phase', choices=['build', 'lc', 'check'])
    ap.add_argument('--run', required=True)
    ap.add_argument('--big', required=True)
    ap.add_argument('--seed', type=int, default=0)
    a = ap.parse_args(argv)
    fn = {'build': metrics_build, 'lc': metrics_lc, 'check': metrics_check}[a.phase]
    M = fn(a.run, a.big)
    M['seed'] = a.seed
    wjson(os.path.join(a.run, 'metrics_%s.json' % a.phase), M)
    print('L34_METRICS %s %s all=%s' % (a.phase, json.dumps(M['criteria']), M['all_criteria_true']))
    return 0 if M['all_criteria_true'] else 1


def cmd_final(argv):
    ap = argparse.ArgumentParser()
    ap.add_argument('--run', required=True)
    ap.add_argument('--pre', action='store_true', help='provisional call before the post-metrics verification: '
                    'writes metrics_final_pre.json, never FAILED.txt')
    a = ap.parse_args(argv)
    run = a.run
    target = os.path.join(run, 'metrics_final_pre.json' if a.pre else 'metrics.json')
    if os.path.exists(target):
        print('L34_FINAL refused: %s exists (no overwrite; repeat in a new run folder or attemptN/)' % target)
        return 2
    M = {'experiment': 'faz5_L34', 'phases': {}, 'call': 'pre (provisional; FAILED.txt not written)' if a.pre else 'final'}
    crit = {}
    for ph in ('build', 'lc', 'check'):
        m = rjson(os.path.join(run, 'metrics_%s.json' % ph))
        M['phases'][ph] = None if m is None else {'criteria': m['criteria'], 'all': m['all_criteria_true']}
        for k, v in (m or {}).get('criteria', {}).items():
            crit['%s.%s' % (ph, k)] = v
        crit['%s.present' % ph] = m is not None
    vf = verify_flags(run, ['final_pre_metrics', 'final_post_metrics'])
    M['verify_final'] = vf
    crit['final.scripts_pre_and_post_metrics'] = vf.get('scripts_final_pre_metrics') and vf.get('scripts_final_post_metrics')
    crit['final.sources_pre_and_post_metrics'] = vf.get('src_final_pre_metrics') and vf.get('src_final_post_metrics')
    pok, pre = prereg_check(run)
    crit['final.prereg'] = pok
    M['prereg'] = pre
    M['criteria'] = {k: bool(v) for k, v in crit.items()}
    M['all_criteria_true'] = all(M['criteria'].values())
    wjson(target, M)
    if not a.pre and not M['all_criteria_true']:
        append(os.path.join(run, 'FAILED.txt'), 'FAILED — on kayitli olcut(ler) tutmadi: ' +
               ', '.join(k for k, v in M['criteria'].items() if not v) + ' (Ayrinti: metrics.json, metrics_<faz>.json)\n')
    print('L34_FINAL %s all=%s' % ('pre' if a.pre else 'final', M['all_criteria_true']))
    if a.pre:
        return 0
    return 0 if M['all_criteria_true'] else 1


def main():
    a = sys.argv[1:]
    if not a:
        raise SystemExit(__doc__)
    c = a[0]
    if c == 'verify':
        cmd_verify(a[1], a[2], a[3])
    elif c == 'prereg':
        cmd_prereg(a[1])
    elif c == 'topo':
        cmd_topo(a[1])
    elif c == 'mkcheck':
        cmd_mkcheck(a[1], a[2], a[3])
    elif c == 'mkneg':
        cmd_mkneg(a[1])
    elif c == 'drytok':
        cmd_drytok(a[1])
    elif c == 'drylean':
        cmd_drylean(*a[1:6])
    elif c == 'olean':
        cmd_olean(a[1])
    elif c == 'metrics':
        sys.exit(cmd_metrics(a[1:]))
    elif c == 'final':
        sys.exit(cmd_final(a[1:]))
    elif c == 'bsrc':
        cmd_bsrc(a[1], a[2])
    elif c == 'drysynth':
        cmd_drysynth(a[1], a[2])
    elif c == 'extract':  # information: mechanical extraction of one declaration (rel, short)
        text, src = base_source(a[1])
        print(json.dumps({'source': src, 'decl': extract_decl(text, a[2])}, ensure_ascii=False, indent=1))
    else:
        raise SystemExit('unknown subcommand ' + c)


if __name__ == '__main__':
    main()
