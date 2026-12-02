"""L34 hazirlik-2, K5: yayimlanacak Lean kaynaginda ic surec atiflarinin taranmasi (yalniz okuma; dosya degistirmez).

Kullanim (proje kokunden):
  <data>/venv/Scripts/python.exe -B code/scripts/L34_prep2_k5scan.py <out_txt> <out_json>

Tarama kapsami: code/lean/Goldbach.lean ve code/lean/Goldbach/**/*.lean (Pilot dahil; .lake haric).
Her eslesme siniflanir: yorum ('m'), kod ('c') ya da dize ('s') icinde (faz5_iplus2_util.classify, degistirilmeden).
Desenler (kategori -> regex) asagida PATTERNS'ta; ciktida her eslesme: dosya:satir:sutun, kategori, sinif, satir metni.
Deterministik; rastgelelik yok.
"""
import json
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from faz5_iplus2_util import classify  # noqa: E402 (degistirilmeden)

ROOT = os.path.abspath(os.path.join(HERE, '..', '..')).replace('\\', '/')
LEAN = ROOT + '/code/lean'

PATTERNS = [
    ('tur', r'\bTur\b'),
    ('critic', r'\bcritic\b'),
    ('reviews_path', r'reviews/'),
    ('state_path', r'state/'),
    ('state_file', r'\b(?:plan|literature|definitions|limits|claims)\.md\b|\bclaims\s*#'),
    ('faz', r'\b[Ff]az\b|\bfaz5\b|\bfaz5_\w*|\bFaz14a'),
    ('milestone', r'\bM[1-8](?:[a-e][0-9]?|b[0-9])?\b'),
    ('surum', r'S[üu]r[üu]m\b'),
    ('round', r'\bLean round\b|\bsmall Lean round\b|\bround 1\.4a\b'),
    ('asama', r'A[şs]ama\b'),
    ('orchestrator', r'\borchestrator\b|\bexperimenter\b|\bedge-hunter\b|\bliterature-scout\b'),
    ('results_path', r'\bresults/'),
    ('prereg', r'\bprereg\b'),
    ('turkish_misc', r'\bge[çc]ersiz\b|\bkarar[ıi]?\b|\bkullan[ıi]c[ıi]\b'),
]


def files():
    out = [os.path.join(LEAN, 'Goldbach.lean')]
    for dp, dn, fn in os.walk(os.path.join(LEAN, 'Goldbach')):
        dn[:] = sorted(d for d in dn if d != '.lake')
        for f in sorted(fn):
            if f.endswith('.lean'):
                out.append(os.path.join(dp, f))
    return sorted(out)


def scan_text(t):
    t = t.replace('\r\n', '\n').replace('\r', '\n')
    cls = classify(t)
    starts = [0]
    for i, ch in enumerate(t):
        if ch == '\n':
            starts.append(i + 1)
    lines = t.split('\n')
    hits = []
    for cat, pat in PATTERNS:
        for m in re.finditer(pat, t):
            i = m.start()
            ln = max(k for k in range(len(starts)) if starts[k] <= i) if i >= 0 else 0
            hits.append({'line': ln + 1, 'col': i - starts[ln] + 1, 'cat': cat, 'match': m.group(0), 'class': cls[i],
                         'text': lines[ln]})
    hits.sort(key=lambda h: (h['line'], h['col'], h['cat']))
    return hits


def main():
    out_txt, out_json = sys.argv[1], sys.argv[2]
    res = {}
    for p in files():
        rel = 'code/lean/' + os.path.relpath(p, LEAN).replace(os.sep, '/')
        with open(p, 'rb') as f:
            t = f.read().decode('utf-8')
        h = scan_text(t)
        if h:
            res[rel] = h
    n_comment = sum(1 for v in res.values() for h in v if h['class'] == 'm')
    n_code = sum(1 for v in res.values() for h in v if h['class'] == 'c')
    n_str = sum(1 for v in res.values() for h in v if h['class'] == 's')
    files_comment = sorted(k for k, v in res.items() if any(h['class'] == 'm' for h in v))
    lines_comment = sorted({(k, h['line']) for k, v in res.items() for h in v if h['class'] == 'm'})
    by_cat = {}
    for v in res.values():
        for h in v:
            key = '%s/%s' % (h['cat'], h['class'])
            by_cat[key] = by_cat.get(key, 0) + 1
    summary = {'n_files_scanned': len(files()), 'n_files_with_hits': len(res),
               'n_files_with_comment_hits': len(files_comment), 'n_comment_hit_lines': len(lines_comment),
               'n_hits_comment': n_comment, 'n_hits_code': n_code, 'n_hits_string': n_str, 'by_category_class': by_cat,
               'files_with_comment_hits': files_comment}
    with open(out_json, 'w', encoding='utf-8', newline='\n') as f:
        f.write(json.dumps({'summary': summary, 'hits': res}, indent=1, ensure_ascii=False) + '\n')
    rows = ['K5 taramasi: ic surec atiflari (yalniz okuma)', json.dumps(summary, ensure_ascii=False), '']
    for k in sorted(res):
        for h in res[k]:
            rows.append('%s:%d:%d\t%s\t%s\t%s' % (k, h['line'], h['col'], h['cat'], h['class'], h['text'].strip()[:200]))
    with open(out_txt, 'w', encoding='utf-8', newline='\n') as f:
        f.write('\n'.join(rows) + '\n')
    print('L34PREP2_K5SCAN files_with_hits=%d comment_hits=%d code_hits=%d string_hits=%d comment_lines=%d' % (
        len(res), n_comment, n_code, n_str, len(lines_comment)))


if __name__ == '__main__':
    main()
