#!/usr/bin/env python3
"""Recompute the SHA-256 values listed in README.md (standard library only, Python >= 3.8).

Checks (each one is skipped if its input is not given or, for a file of this repository, not present):

  1. lean/Goldbach/Statement.lean, complete file           -> STATEMENT_FULL
  2. the same file normalised by rule (R1)-(R5) below
     (comments removed)                                     -> STATEMENT_STRIPPED
  3. object files of Mathlib and of all packages, from a
     package directory (lean/.lake/packages after
     `lake exe cache get`), or from the recorded per-file
     list logs/faz5_M8c/20261129-234328/big/packages_olean_sha256.tsv
                                                            -> MATHLIB_LIST, ALL_PACKAGES_LIST
  4. every line "<sha256>  <path>" (two spaces) of a manifest such as MANIFEST.sha256 of this repository;
     the form "<sha256> *<path>" is also accepted

Usage (from the repository root; `python` is a Python 3 interpreter, on Windows also `py`):
  python scripts/verify_hashes.py
  python scripts/verify_hashes.py --packages lean/.lake/packages    (after `lake exe cache get` in lean/)
  python scripts/verify_hashes.py --manifest MANIFEST.sha256
Exit code 0 iff every check that ran gave the expected value. A directory given with --packages that does not exist is
reported as a failed check, with a message.

List format: one line "<sha256>  <path>\\n" per .olean file, lower-case hex, '/' as
separator, lines sorted by path in code-point order, UTF-8. For the Mathlib list the path is relative to the package
directory (it begins with ".lake/build/"); for the list of all packages it is relative to .lake/packages (it begins
with the package directory name).

Rule (R1)-(R5): R1 CRLF/CR -> LF. R2 remove block comments /- ... -/ (nested, incl. /-- and /-!) and line comments
-- ... end of line (undefined if the file contains a string literal: the script stops). R3 delete the lines that
carried comment text and are blank after R2. R4 strip trailing whitespace. R5 collapse runs of blank lines to one,
drop leading and trailing blank lines, end with a single LF.
"""
import argparse
import hashlib
import os
import sys

# Repository versions 1.1.0 and 1.2.0 (C_A = 311/100; same Lean sources). Versions 1.0.0 and 1.0.1 (C_A = 22/5) had
# STATEMENT_FULL ae3d32a8535896d23691b9274b841597bd519016d37a5a90bed1bb86059baa17 and
# STATEMENT_STRIPPED 04ccd73dbd8d27c5e5eb2bc771abeeea01f77a54adfb02371c289631fa1eeca0; the object-file lists
# (Mathlib, all packages) are the same in all four versions.
STATEMENT_FULL = "b63ddde78dfa4bb8c087c2f17edfb4807207888b3cc7927d3ccb4dc640d44843"
STATEMENT_STRIPPED = "ee398ed1e8ce3e4a5fd142131796f35c449bdc922d950ae3b71ec4fa5393432b"
MATHLIB_LIST = "4ff47481f84e7410951164f24507ff6dbfe7a3a183b6890b0210c454f80eb585"
ALL_PACKAGES_LIST = "9f57f8e7aee2b43b9672f171322df5fdfbf965331cf2cf010535397182c0cb54"
N_OLEAN_ALL = 9049


def sha_bytes(b):
    return hashlib.sha256(b).hexdigest()


def sha_file(p):
    h = hashlib.sha256()
    with open(p, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def normalise(lines):
    lines = [l.rstrip() for l in lines]
    res = []
    for l in lines:
        if l == "" and res and res[-1] == "":
            continue
        res.append(l)
    while res and res[0] == "":
        res.pop(0)
    while res and res[-1] == "":
        res.pop()
    return "\n".join(res) + "\n"


def lean_rule(raw):
    t = raw.replace("\r\n", "\n").replace("\r", "\n")
    marked = []
    i, n, depth = 0, len(t), 0
    while i < n:
        if depth == 0 and t.startswith("--", i):
            j = t.find("\n", i)
            j = n if j < 0 else j
            marked.append("\x00" * (j - i))
            i = j
            continue
        if t.startswith("/-", i):
            depth += 1
            marked.append("\x00\x00")
            i += 2
            continue
        if depth > 0 and t.startswith("-/", i):
            depth -= 1
            marked.append("\x00\x00")
            i += 2
            continue
        if depth > 0:
            marked.append("\n" if t[i] == "\n" else "\x00")
            i += 1
            continue
        marked.append(t[i])
        i += 1
    if depth != 0:
        raise SystemExit("unbalanced block comment")
    m = "".join(marked)
    if '"' in m.replace("\x00", ""):
        raise SystemExit("string literal outside comments: rule (R1)-(R5) is not defined for this file")
    keep = []
    for l in m.split("\n"):
        had_comment = "\x00" in l
        l2 = l.replace("\x00", "")
        if had_comment and l2.strip() == "":
            continue
        keep.append(l2)
    return normalise(keep)


def list_hashes(rows):
    """rows: iterable of (package, relpath, sha256)."""
    rows = list(rows)
    ml = [r for r in rows if r[0] == "mathlib"]
    lst_m = "".join("%s  %s\n" % (r[2], r[1]) for r in sorted(ml, key=lambda r: r[1]))
    lst_a = "".join("%s  %s/%s\n" % (r[2], r[0], r[1]) for r in sorted(rows, key=lambda r: (r[0], r[1])))
    return (len(ml), sha_bytes(lst_m.encode("utf-8")), len(rows), sha_bytes(lst_a.encode("utf-8")))


def rows_from_packages(pkgdir):
    rows = []
    pkgs = sorted(os.listdir(pkgdir))
    for k, pkg in enumerate(pkgs):
        bdir = os.path.join(pkgdir, pkg, ".lake", "build")
        if not os.path.isdir(bdir):
            continue
        print("  hashing package %d/%d: %s" % (k + 1, len(pkgs), pkg), flush=True)
        for dp, dn, fn in os.walk(bdir):
            dn.sort()
            for f in sorted(fn):
                if f.endswith(".olean"):
                    p = os.path.join(dp, f)
                    rel = os.path.relpath(p, os.path.join(pkgdir, pkg)).replace("\\", "/")
                    rows.append((pkg, rel, sha_file(p)))
    return rows


def rows_from_tsv(tsv):
    rows = []
    with open(tsv, encoding="utf-8") as f:
        head = f.readline().rstrip("\n").split("\t")
        ip, ir, ih = head.index("package"), head.index("relpath"), head.index("sha256")
        for line in f:
            c = line.rstrip("\n").split("\t")
            if len(c) > max(ip, ir, ih):
                rows.append((c[ip], c[ir], c[ih]))
    return rows


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--repo", default=os.path.dirname(here), help="repository root (default: parent of scripts/)")
    ap.add_argument("--packages", help="a .lake/packages directory to hash (reads every .olean)")
    ap.add_argument("--olean-tsv", help="per-file list (package, relpath, ..., sha256) to recompute the list hashes from")
    ap.add_argument("--manifest", help="a manifest with lines '<sha256>  <path>' to verify, paths relative to --repo")
    a = ap.parse_args()
    ok = True
    results = []

    def report(name, got, exp):
        nonlocal ok
        good = (got == exp)
        ok = ok and good
        results.append((name, good))
        print("%-34s %s  %s" % (name, "OK  " if good else "FAIL", got))
        if not good:
            print("%-34s       expected %s" % ("", exp))

    stmt = os.path.join(a.repo, "lean", "Goldbach", "Statement.lean")
    if os.path.isfile(stmt):
        raw = open(stmt, "rb").read()
        report("Statement.lean (complete file)", sha_bytes(raw), STATEMENT_FULL)
        report("Statement.lean (rule R1-R5)", sha_bytes(lean_rule(raw.decode("utf-8")).encode("utf-8")),
               STATEMENT_STRIPPED)
    else:
        print("skip: %s not found" % stmt)

    tsv = a.olean_tsv
    if tsv is None:
        cand = os.path.join(a.repo, "logs", "faz5_M8c", "20261129-234328", "big", "packages_olean_sha256.tsv")
        tsv = cand if os.path.isfile(cand) else None
    if tsv:
        nm, hm, na, ha = list_hashes(rows_from_tsv(tsv))
        print("olean list from %s: %d Mathlib files, %d files in all packages" % (tsv, nm, na))
        report("Mathlib .olean list (recorded)", hm, MATHLIB_LIST)
        report("all packages .olean list (rec.)", ha, ALL_PACKAGES_LIST)
        report("number of .olean files (rec.)", str(na), str(N_OLEAN_ALL))
    if a.packages and not os.path.isdir(a.packages):
        ok = False
        print("--packages: directory not found: %s" % a.packages)
        print("  It is created by `lake exe cache get`, run in lean/ (see README.md); this check did not run.")
    elif a.packages:
        nm, hm, na, ha = list_hashes(rows_from_packages(a.packages))
        print("olean list from %s: %d Mathlib files, %d files in all packages" % (a.packages, nm, na))
        report("Mathlib .olean list (local)", hm, MATHLIB_LIST)
        report("all packages .olean list (local)", ha, ALL_PACKAGES_LIST)
        report("number of .olean files (local)", str(na), str(N_OLEAN_ALL))

    if a.manifest:
        bad = 0
        n = 0
        with open(a.manifest, encoding="utf-8") as f:
            for line in f:
                line = line.rstrip("\n")
                if not line or line.startswith("#"):
                    continue
                h, p = line.split(" ", 1)
                p = p.lstrip(" *")
                n += 1
                q = os.path.join(a.repo, p)
                if not os.path.isfile(q) or sha_file(q) != h:
                    bad += 1
                    print("manifest mismatch: %s" % p)
        good = bad == 0
        ok = ok and good
        print("%-34s %s  %d files, %d mismatches" % ("manifest", "OK  " if good else "FAIL", n, bad))

    print("ALL_OK" if ok else "SOME_CHECK_FAILED")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
