"""Extract `#print axioms` outputs from a lake build log, one complete entry per line.

Usage: python -B code/scripts/extract_print_axioms.py <build_log> <start_marker> <end_marker> <out_file>

Lean wraps long `info: ... depends on axioms: [a, b,\n c]` messages over several lines; a plain
`grep` keeps only the first physical line (<internal> M1, K1). This script takes the section of the log
between the two marker lines, joins each `depends on axioms: [...]` message up to its closing `]`
(and keeps `does not depend on any axioms` messages), collapses internal whitespace and writes one
entry per line. Nothing else is changed.
"""
import re
import sys

log, start, end, out = sys.argv[1:5]
txt = open(log, encoding="utf-8", errors="replace").read()
if start:
    txt = txt.split(start)[-1]
if end:
    txt = txt.split(end)[0]
entries = []
for m in re.finditer(r"(info: \S+ '\S+?' depends on axioms: \[[^\]]*\])|(info: \S+ '\S+?' does not depend on any axioms)",
                     txt, re.S):
    entries.append(" ".join(m.group(0).split()))
open(out, "w", encoding="utf-8").write("\n".join(entries) + ("\n" if entries else ""))
print(len(entries))
