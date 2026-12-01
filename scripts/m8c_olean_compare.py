"""Phase 5 M8c: compare a sha256 list of .lake/build with the M8b end list (results/faz5_M8b/20261129-213746/
build_sha256_end.txt, list sha256 869df27a...).

Usage: python -B code/scripts/m8c_olean_compare.py <m8b_list> <new_list> <out_json> [new_module ...]

"old .olean" = every `./lib/lean/Goldbach/**.olean` path of the M8b list, i.e. all Goldbach .olean except the root
`./lib/lean/Goldbach.olean` (expected: 128). The root files (`./lib/lean/Goldbach.*`, `./ir/Goldbach.*`) and the files
of the new modules given on the command line (e.g. Goldbach.Statement) are reported separately.
Exit 0 iff the 128 old .olean are all present in the new list with the same sha256 (and there are exactly 128).
"""
import json
import re
import sys


def hashes(p):
    d = {}
    with open(p, encoding="utf-8", errors="replace") as f:
        for line in f:
            m = re.match(r"^([0-9a-f]{64})\s+\*?(.+?)\s*$", line)
            if m:
                d[m.group(2)] = m.group(1)
    return d


def is_root(path):
    return re.match(r"^\./(lib/lean|ir)/Goldbach\.[^/]+$", path) is not None


def module_prefixes(mods):
    out = []
    for m in mods:
        rel = m.replace(".", "/")
        out.append("./lib/lean/" + rel + ".")
        out.append("./ir/" + rel + ".")
    return out


def main():
    m8b, new, outp = sys.argv[1:4]
    newmods = sys.argv[4:]
    a, b = hashes(m8b), hashes(new)
    old_olean = sorted(p for p in a if p.startswith("./lib/lean/Goldbach/") and p.endswith(".olean"))
    eq = [p for p in old_olean if b.get(p) == a[p]]
    missing = [p for p in old_olean if p not in b]
    diff = [p for p in old_olean if p in b and b[p] != a[p]]
    pref = module_prefixes(newmods)
    is_new = lambda p: any(p.startswith(x) for x in pref)
    other = sorted(p for p in a if not is_root(p) and p not in old_olean)
    other_diff = [p for p in other if b.get(p) != a[p]]
    root_paths = sorted(p for p in set(a) | set(b) if is_root(p))
    root_changed = [p for p in root_paths if a.get(p) != b.get(p)]
    added = sorted(p for p in b if p not in a)
    added_new = [p for p in added if is_new(p)]
    added_other = [p for p in added if not is_new(p) and not is_root(p)]
    res = {
        "m8b_list": m8b, "new_list": new, "new_modules": newmods,
        "n_files_m8b": len(a), "n_files_new": len(b),
        "n_old_olean": len(old_olean), "n_old_olean_equal": len(eq),
        "old_olean_missing": missing, "old_olean_differ": diff,
        "old_olean_all_equal": len(old_olean) == 128 and len(eq) == 128,
        "n_other_nonroot_files_m8b": len(other), "other_nonroot_files_differ_or_missing": other_diff,
        "root_files_changed": root_changed,
        "added_files_new_modules": added_new, "added_files_other": added_other,
    }
    with open(outp, "w", encoding="utf-8") as f:
        json.dump(res, f, indent=1)
    print("M8C_OLEAN n_old=%d equal=%d missing=%d differ=%d other_differ=%d root_changed=%d added_new=%d added_other=%d"
          % (len(old_olean), len(eq), len(missing), len(diff), len(other_diff), len(root_changed), len(added_new),
             len(added_other)))
    sys.exit(0 if res["old_olean_all_equal"] else 1)


if __name__ == "__main__":
    main()
