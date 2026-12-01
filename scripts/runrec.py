"""Ortak koşu kaydı yardımcıları (command.txt, seeds.txt, env.txt, log.txt).

Kullanım: rr = RunRec('deney_adi', [kod dosyalari]); rr.log('...'); rr.finish(metrics)
"""
import datetime
import hashlib
import json
import os
import platform
import sys

ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), '..', '..'))


def sha256_file(p):
    h = hashlib.sha256()
    with open(p, 'rb') as f:
        for chunk in iter(lambda: f.read(1 << 20), b''):
            h.update(chunk)
    return h.hexdigest()


def sha256_bytes(b):
    return hashlib.sha256(b).hexdigest()


class RunRec:
    def __init__(self, name, code_files, seeds='yok (deterministik)', extra_env=None):
        ts = datetime.datetime.now().strftime('%Y%m%d-%H%M%S')
        self.dir = os.path.join(ROOT, 'results', name, ts)
        os.makedirs(self.dir, exist_ok=False)
        self.ts = ts
        self._log = open(os.path.join(self.dir, 'log.txt'), 'w', encoding='utf-8', newline='\n')
        with open(os.path.join(self.dir, 'command.txt'), 'w', encoding='utf-8', newline='\n') as f:
            f.write('cwd: ' + os.getcwd() + '\n')
            f.write('cmd: ' + sys.executable + ' -B ' + ' '.join(sys.argv) + '\n')
        with open(os.path.join(self.dir, 'seeds.txt'), 'w', encoding='utf-8', newline='\n') as f:
            f.write(seeds + '\n')
        with open(os.path.join(self.dir, 'env.txt'), 'w', encoding='utf-8', newline='\n') as f:
            f.write('python ' + sys.version + '\n')
            f.write('platform ' + platform.platform() + '\n')
            f.write('processor ' + platform.processor() + '\n')
            for k, v in (extra_env or {}).items():
                f.write(f'{k} {v}\n')
            for p in code_files:
                ap = os.path.abspath(p)
                f.write(f'sha256 {ap} {sha256_file(ap)}\n')

    def log(self, *a):
        s = ' '.join(str(x) for x in a)
        print(s)
        self._log.write(s + '\n')
        self._log.flush()

    def write(self, fname, text):
        with open(os.path.join(self.dir, fname), 'w', encoding='utf-8', newline='\n') as f:
            f.write(text)

    def finish(self, metrics):
        with open(os.path.join(self.dir, 'metrics.json'), 'w', encoding='utf-8', newline='\n') as f:
            json.dump(metrics, f, ensure_ascii=False, indent=2)
        self.log('RUN_DIR', self.dir)
        self._log.close()
