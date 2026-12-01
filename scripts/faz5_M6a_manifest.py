"""Phase 5 Lean M6a: print `name rev` for every package of a lake-manifest.json (replaces the former inline
`python -c` of the build scripts; task rule: no `python -c`).
Usage: python -B code/scripts/faz5_M6a_manifest.py <lake-manifest.json>
"""
import json
import sys

m = json.load(open(sys.argv[1], encoding="utf-8"))
for p in m["packages"]:
    print(p["name"], p["rev"])
