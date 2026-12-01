"""Lean sertifika ureteclerinin ortak parametreleri (definitions.md surumleri).

Ureteclerin (gen_all.py / gen_sharp.py / check_sharp.py, gen_estar_2c.py, cert_box_2b.py) hepsi parametreleri ve
a_0 formulunu buradan okur; `--params <surum>` ile secilir. Varsayilan: gecerli surum (1.3).

* "1.1": definitions.md Surum 1.1 (C = 513/100), kappa = 937/2000, a_0 = Lemma U (Rev. 1) (lemmas_4c_part3.md §5R),
  A0 = 102757/10000 (adim 2b). Yalniz geriye donuk yeniden uretim (bayt-ayni kontrol) icin; GECERSIZ (Surum 1.3).
* "1.3": definitions.md Surum 1.3 (C = 22/5), kappa = 3773/10000, a_0 = a_0-natural (Lemma U-natural,
  lemmas_4c_part4.md §4). A0 (a_0-natural'in rasyonel ust siniri) on kayitli kurala gore secilir
  (results/faz5_const44/<damga>/prereg.md); deger burada sabitlenir.
b, lambda, N_*, X_0, n_0^{D1}, n_0^zeta, P = 10^4 iki surumde ayni.
"""
from fractions import Fraction as Fr

COMMON = {
    "b": Fr(207, 50),
    "lam": Fr(667, 1250),
    "Ns": Fr(64670000000000),
    "X0": Fr(4 * 10 ** 18),
    "n0D1": Fr(372453, 500000),
    "n0z": Fr(3091053, 500000),
}

VERSIONS = {
    "1.1": dict(COMMON, version="1.1", label="Sürüm 1.1", kap=Fr(937, 2000), a0_formula="rev1",
                A0=Fr(102757, 10000), CA=Fr(513, 100),
                coarse_ref="results/4d_C_lean/20261126-231232/metrics.json",
                box_src="results/faz5_step2b/20261127-001110"),
    "1.3": dict(COMMON, version="1.3", label="Sürüm 1.3", kap=Fr(3773, 10000), a0_formula="natural",
                A0=Fr(7440, 1000), CA=Fr(22, 5),
                coarse_ref="results/4d_C_A6sharp/20261127-153308/metrics.json",
                box_src="results/faz5_const44, cert_box_2b.py --params 1.3"),
}

_CUR = {"v": "1.3"}


def use(version):
    if version not in VERSIONS:
        raise SystemExit(f"bilinmeyen parametre surumu {version!r}; secenekler: {sorted(VERSIONS)}")
    _CUR["v"] = version
    return VERSIONS[version]


def P():
    return VERSIONS[_CUR["v"]]


def lean_q(x):
    """Fraction -> Lean literal text `p / q` (no type ascription)."""
    x = Fr(x)
    return f"{x.numerator}" if x.denominator == 1 else f"{x.numerator} / {x.denominator}"
