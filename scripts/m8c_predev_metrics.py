"""Phase 5 M8c start snapshot: metrics.json from olean_compare_predev.json and the sha256 of the hash list.
Usage: python -B code/scripts/m8c_predev_metrics.py <run_dir>
"""
import hashlib
import json
import os
import sys

run = sys.argv[1]
c = json.load(open(os.path.join(run, "olean_compare_predev.json"), encoding="utf-8"))
lst = os.path.join(run, "build_sha256_predev.txt")
sha = hashlib.sha256(open(lst, "rb").read()).hexdigest()
m8b_sha = "869df27a5da7a86d0a244210020b026b07902d51e91fe669c13f3b59fc52c39a"
out = {
    "experiment": "faz5_M8c_predev",
    "n_old_olean": c["n_old_olean"],
    "n_old_olean_equal": c["n_old_olean_equal"],
    "old_olean_all_equal": c["old_olean_all_equal"],
    "n_files_build": c["n_files_new"],
    "build_list_sha256": sha,
    "build_list_identical_to_m8b_end": sha == m8b_sha,
    "m8b_end_list_sha256": m8b_sha,
}
json.dump(out, open(os.path.join(run, "metrics.json"), "w", encoding="utf-8"), indent=1)
print(json.dumps(out))
