"""M8 koşularının env.txt dosyalarındaki donanım satırlarını (OS, CPU, RAM GB, RAM free GB at start) okur.
YENİ ÖLÇÜM YAPILMAZ: makineden bilgi alınmaz, yalnız koşu anında yazılmış env.txt satırları kopyalanır.
Ana adı (hostname) metrics'e yazılmaz (OS satırının 2. alanı maskelenir).
Kullanım: python -B code/scripts/m8_hardware.py
"""
import glob
import os
import re
import sys

sys.path.insert(0, os.path.dirname(__file__))
from runrec import RunRec, ROOT, sha256_file  # noqa: E402

KEYS = {'OS': 'os', 'CPU': 'cpu', 'RAM GB': 'ram_gb', 'RAM free GB at start': 'ram_free_gb_at_start'}


def main():
    envs = sorted(glob.glob(os.path.join(ROOT, 'results', 'faz5_M8*', '*', 'env.txt')))
    rr = RunRec('M8_hardware', [__file__, os.path.join(os.path.dirname(__file__), 'runrec.py')])
    runs = {}
    for p in envs:
        rel = os.path.relpath(p, ROOT).replace('\\', '/')
        d = {'env_sha256': sha256_file(p)}
        for i, l in enumerate(open(p, encoding='utf-8', errors='replace').read().split('\n'), 1):
            m = re.match(r'^(OS|CPU|RAM GB|RAM free GB at start): (.*)$', l.rstrip('\r'))
            if m:
                v = m.group(2).rstrip()
                if m.group(1) == 'OS':
                    parts = v.split(' ')
                    if len(parts) > 1:
                        parts[1] = '<host>'
                    v = ' '.join(parts)
                d[KEYS[m.group(1)]] = v
                d[KEYS[m.group(1)] + '_line'] = i
        d['has_hardware'] = 'cpu' in d and 'ram_gb' in d
        runs[rel] = d
        rr.log(rel, {k: v for k, v in d.items() if not k.endswith('_line')})
    main_runs = {
        'M8a_clean_build': 'results/faz5_M8a/20261129-204832/env.txt',
        'M8b_kernel_replay': 'results/faz5_M8b/20261129-213746/env.txt',
        'M8c': 'results/faz5_M8c/20261129-234328/env.txt',
        'M8c_mini': 'results/faz5_M8c_mini/20261130-125444/env.txt',
    }
    sel = {k: runs.get(v) for k, v in main_runs.items()}
    hw = [(r.get('cpu'), r.get('ram_gb')) for r in runs.values() if r['has_hardware']]
    m = {'source': 'env.txt satirlari (kosu aninda yazilmis); yeni olcum yok',
         'n_env_files': len(envs), 'n_with_hardware': len(hw), 'runs': runs, 'main_runs': sel,
         'all_with_hardware_same_cpu_ram': len(set(hw)) == 1, 'cpu_ram_values': sorted(set(map(str, hw))),
         'not_recorded': 'cekirdek/izlek sayisi, RAM turu/hizi, disk: env.txt dosyalarinda YOK (CALISTIRILMADI)'}
    rr.finish(m)


if __name__ == '__main__':
    main()
