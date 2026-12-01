"""Statement.lean'in yorumları çıkarılmış metninin sha256'sı ile appC'deki verbatim bloğunun sha256'sı.

SALT OKUMA (Lean derlemesi yok; paper/ yalnız okunur).

Kural R (hesaptan ÖNCE yazıldı; iki metne aynı normalleştirme uygulanır):
 R1. Dosya UTF-8 olarak okunur; CRLF ve CR -> LF.
 R2. (yalnız Lean) Yorumlar Lean sözdizimiyle kaldırılır: '/-' ile açılıp '-/' ile kapanan blok yorumlar
     ('/--' doc-string ve '/-!' modül yorumu dahil; Lean'deki gibi İÇ İÇE geçebilir) ve blok yorum dışında
     '--' ile başlayıp satır sonuna kadar giden satır yorumları. Dize sabiti (") içeren dosyada kural tanımsızdır:
     betik bu durumda durur (Statement.lean'de dize yoktur, betik denetler).
 R3. (yalnız Lean) Yorum kaldırıldıktan sonra yalnız boşluktan oluşan ve ÖNCEDEN yorum metni taşıyan satırlar silinir
     (boş satıra dönüştürülmez); özgün boş satırlar korunur.
 R4. Her satırın sonundaki boşluklar silinir.
 R5. Art arda gelen boş satırlar teke indirilir; baştaki ve sondaki boş satırlar silinir; metin tek bir '\\n' ile biter.
 appC bloğu: paper/sections/appC*.tex içinde '\\begin{verbatim}' satırı ile '\\end{verbatim}' satırı ARASINDAKİ satırlar
 (bu iki satır hariç); yalnız R1, R4, R5 uygulanır. Dosyada birden fazla verbatim bloğu varsa betik durur.
Ek bilgi (karşılaştırma ölçütü değil): normalleştirilmemiş appC bloğunun ve tam Statement.lean'in sha256'sı; eşit
değilse ilk farklı satır.
Kullanım: python -B code/scripts/statement_hash.py
"""
import glob
import os
import sys

sys.path.insert(0, os.path.dirname(__file__))
from runrec import RunRec, ROOT, sha256_bytes, sha256_file  # noqa: E402

LEAN = os.path.join(ROOT, 'code', 'lean', 'Goldbach', 'Statement.lean')


def normalise(lines):
    lines = [l.rstrip() for l in lines]
    res = []
    for l in lines:
        if l == '' and res and res[-1] == '':
            continue
        res.append(l)
    while res and res[0] == '':
        res.pop(0)
    while res and res[-1] == '':
        res.pop()
    return '\n'.join(res) + '\n'


def lean_rule(raw):
    t = raw.replace('\r\n', '\n').replace('\r', '\n')
    # yorum işaretli metin: yorum karakterleri \x00; satır yorumu da işaretlensin
    marked = []
    i, n, depth = 0, len(t), 0
    while i < n:
        if depth == 0 and t.startswith('--', i):
            j = t.find('\n', i)
            j = n if j < 0 else j
            marked.append('\x00' * (j - i))
            i = j
            continue
        if t.startswith('/-', i):
            depth += 1
            marked.append('\x00\x00')
            i += 2
            continue
        if depth > 0 and t.startswith('-/', i):
            depth -= 1
            marked.append('\x00\x00')
            i += 2
            continue
        if depth > 0:
            marked.append('\n' if t[i] == '\n' else '\x00')
            i += 1
            continue
        marked.append(t[i])
        i += 1
    assert depth == 0
    m = ''.join(marked)
    # dize sabiti denetimi yalnız yorum DIŞINDAKİ metinde (ilk koşu 20261130-171229 bu denetimi tüm dosyada yaptı: FAILED)
    assert '"' not in m.replace('\x00', ''), 'yorum disinda dize sabiti var; kural R tanimsiz'
    keep = []
    for l in m.split('\n'):
        had_comment = '\x00' in l
        l2 = l.replace('\x00', '')
        if had_comment and l2.strip() == '':
            continue  # R3
        keep.append(l2)
    return normalise(keep)


def main():
    cands = sorted(glob.glob(os.path.join(ROOT, 'paper', 'sections', 'appC*.tex')))
    assert len(cands) == 1, cands
    tex = cands[0]
    rr = RunRec('statement_hash', [__file__, os.path.join(os.path.dirname(__file__), 'runrec.py')],
                extra_env={'girdi_Statement.lean_sha256': sha256_file(LEAN), 'girdi_appC_sha256': sha256_file(tex),
                           'girdi_appC_yol': tex})
    raw = open(LEAN, 'rb').read().decode('utf-8')
    lean_txt = lean_rule(raw)
    tl = open(tex, 'rb').read().decode('utf-8').replace('\r\n', '\n').replace('\r', '\n').split('\n')
    b = [i for i, l in enumerate(tl) if l.strip() == '\\begin{verbatim}']
    e = [i for i, l in enumerate(tl) if l.strip() == '\\end{verbatim}']
    assert len(b) == 1 and len(e) == 1 and b[0] < e[0], (b, e)
    block_lines = tl[b[0] + 1:e[0]]
    block_raw = '\n'.join(block_lines) + '\n'
    block_txt = normalise(block_lines)
    sha_lean = sha256_bytes(lean_txt.encode('utf-8'))
    sha_block = sha256_bytes(block_txt.encode('utf-8'))
    equal = sha_lean == sha_block
    rr.log('(i) Statement.lean, kural R ile:', sha_lean, 'satir', lean_txt.count('\n'), 'bayt', len(lean_txt.encode()))
    rr.log('(ii) appC verbatim, R1+R4+R5 ile:', sha_block, 'satir', block_txt.count('\n'), 'bayt', len(block_txt.encode()))
    rr.log('esit:', equal)
    first_diff = None
    if not equal:
        a, c = lean_txt.split('\n'), block_txt.split('\n')
        for k in range(max(len(a), len(c))):
            x = a[k] if k < len(a) else None
            y = c[k] if k < len(c) else None
            if x != y:
                first_diff = {'line': k + 1, 'lean': x, 'appC': y}
                break
        rr.log('ilk fark:', first_diff)
    # results/ altına kod ya da makale kopyası konmaz: yalnız sha'lar ve (eşit değilse) ilk fark satırı kaydedilir.
    m = {
        'rule': 'R1-R5 (code/scripts/statement_hash.py docstring)',
        'statement_lean_path': 'code/lean/Goldbach/Statement.lean',
        'statement_lean_full_sha256': sha256_file(LEAN),
        'statement_lean_full_sha256_matches_appC_printed': None,
        'appC_path': os.path.relpath(tex, ROOT).replace('\\', '/'),
        'appC_verbatim_tex_lines': [b[0] + 2, e[0]],
        'sha256_i_statement_stripped': sha_lean,
        'sha256_ii_appC_block_normalised': sha_block,
        'equal': equal,
        'first_diff': first_diff,
        'info_sha256_appC_block_raw': sha256_bytes(block_raw.encode('utf-8')),
        'info_lines_i': lean_txt.count('\n'), 'info_lines_ii': block_txt.count('\n'),
    }
    # appC'de basılan tam dosya sha'sı (allowbreak'ler çıkarılarak) ile karşılaştır
    full = ''.join(tl)
    import re
    mm = re.search(r'\\texttt\{((?:[0-9a-f]{8}\\allowbreak\s*)+[0-9a-f]{8})\}', full)
    if mm:
        printed = re.sub(r'\\allowbreak\s*', '', mm.group(1))
        m['appC_printed_full_sha256'] = printed
        m['statement_lean_full_sha256_matches_appC_printed'] = printed == sha256_file(LEAN)
    rr.finish(m)


if __name__ == '__main__':
    main()
