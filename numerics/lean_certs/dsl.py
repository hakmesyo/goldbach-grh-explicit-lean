"""Kucuk ifade DSL'i: ayni agactan (i) Lean tanimi, (ii) Lean Enc ispati (rasyonel kapsamalar, norm_num yan kosullari),
(iii) arb degerlendirmesi (capraz kontrol) uretilir.

Her dugum: lean() -> Lean ifadesi (tam parantezli), arb() -> arb degeri, enc(ctx) -> (lo, hi, kanit adi/terimi).
Rasyonel sinirlar disa dogru SIG anlamli basamaga yuvarlanir; her yan kosul kesin Fraction ile onceden kontrol edilir.
"""
from fractions import Fraction as Fr
from math import isqrt

from flint import arb, fmpq

SIG = 18           # dugum sinirlari: anlamli basamak
LOG_B = 44         # log serisinde x' icin ikili basamak
LOG_TOL = Fr(1, 10 ** 15)   # log serisi kalan terimi hedefi
L2C = Fr(287209, 414355)
L2E = Fr(1, 10 ** 10)


# ------------------------------------------------------------------ rasyonel yardimcilar
def _ilog10(x):
    """floor(log10(x)) for Fraction x > 0."""
    n, d = x.numerator, x.denominator
    e = len(str(n)) - len(str(d))
    # duzelt
    while Fr(10) ** e > x:
        e -= 1
    while Fr(10) ** (e + 1) <= x:
        e += 1
    return e


def rnd_dn(x, sig=SIG):
    x = Fr(x)
    if x == 0:
        return x
    if len(str(x.numerator)) + len(str(x.denominator)) <= 2 * sig + 4:
        return x
    if x < 0:
        return -rnd_up(-x, sig)
    k = sig - 1 - _ilog10(x)
    if k >= 0:
        return Fr((x.numerator * 10 ** k) // x.denominator, 10 ** k)
    m = 10 ** (-k)
    return Fr((x.numerator // (x.denominator * m)) * m)


def rnd_up(x, sig=SIG):
    x = Fr(x)
    if x == 0:
        return x
    if len(str(x.numerator)) + len(str(x.denominator)) <= 2 * sig + 4:
        return x
    if x < 0:
        return -rnd_dn(-x, sig)
    k = sig - 1 - _ilog10(x)
    if k >= 0:
        return Fr(-((-x.numerator * 10 ** k) // x.denominator), 10 ** k)
    m = 10 ** (-k)
    return Fr(-((-x.numerator) // (x.denominator * m)) * m)


def R(x):
    """Fraction -> Lean real literal."""
    x = Fr(x)
    if x.denominator == 1:
        return f"({x.numerator} : ℝ)"
    return f"({x.numerator} / {x.denominator} : ℝ)"


def A(x):
    x = Fr(x)
    return arb(fmpq(x.numerator, x.denominator))


def sqrt_dn(a, sig=SIG):
    """l <= sqrt(a), l rational with about sig digits, l^2 <= a."""
    a = Fr(a)
    assert a >= 0
    if a == 0:
        return Fr(0)
    e = _ilog10(a) // 2
    k = sig - 1 - e
    if k >= 0:
        m = (a.numerator * 10 ** (2 * k)) // a.denominator
        l = Fr(isqrt(m), 10 ** k)
    else:
        l = Fr(isqrt(a.numerator // a.denominator))
    assert l * l <= a
    return l


def sqrt_up(b, sig=SIG):
    b = Fr(b)
    assert b >= 0
    if b == 0:
        return Fr(0)
    e = _ilog10(b) // 2
    k = max(sig - 1 - e, 0)
    m = -((-b.numerator * 10 ** (2 * k)) // b.denominator)
    r = isqrt(m)
    if r * r < m:
        r += 1
    u = Fr(r, 10 ** k)
    assert u * u >= b
    return u


def icbrt(n):
    lo, hi = 0, 1
    while hi ** 3 <= n:
        hi *= 2
    while lo < hi - 1:
        mid = (lo + hi) // 2
        if mid ** 3 <= n:
            lo = mid
        else:
            hi = mid
    return lo


def cbrt_dn(a, sig=SIG):
    a = Fr(a)
    e = _ilog10(a) // 3
    k = sig - 1 - e
    m = (a.numerator * 10 ** (3 * k)) // a.denominator
    l = Fr(icbrt(m), 10 ** k)
    assert l ** 3 <= a
    return l


def cbrt_up(b, sig=SIG):
    b = Fr(b)
    e = _ilog10(b) // 3
    k = sig - 1 - e
    m = -((-b.numerator * 10 ** (3 * k)) // b.denominator)
    r = icbrt(m)
    if r ** 3 < m:
        r += 1
    u = Fr(r, 10 ** k)
    assert u ** 3 >= b
    return u


def _series(x, n):
    return sum(x ** (i + 1) / (i + 1) for i in range(n))


def log_cert(q, lower):
    """Lean certificate for l <= log q (lower) or log q <= u. Returns (value, lean proof term)."""
    q = Fr(q)
    assert q > 0
    import math
    t = math.log2(q.numerator) - math.log2(q.denominator)
    k = round(t)
    up = k >= 0
    k = abs(k)
    if up:
        xe = 1 - q / Fr(2) ** k            # q = 2^k (1 - xe)
    else:
        xe = 1 - q * Fr(2) ** k            # q = (1 - xe) / 2^k
    # lower bound of log q needs x' >= xe ; upper needs x' <= xe
    sc = Fr(2) ** LOG_B
    if lower:
        xp = Fr(-((-xe.numerator * 2 ** LOG_B) // xe.denominator), 2 ** LOG_B)
        assert xp >= xe
    else:
        xp = Fr((xe.numerator * 2 ** LOG_B) // xe.denominator, 2 ** LOG_B)
        assert xp <= xe
    ax = abs(xp)
    assert ax < 1
    n = 1
    while ax ** (n + 1) / (1 - ax) > LOG_TOL:
        n += 1
    S = _series(xp, n)
    Rm = ax ** (n + 1) / (1 - ax)
    if up and lower:
        v = k * (L2C - L2E) - S - Rm
        lem = "log_ge_up"
    elif up and not lower:
        v = k * (L2C + L2E) - S + Rm
        lem = "log_le_up"
    elif lower:
        v = -(k * (L2C + L2E)) - S - Rm
        lem = "log_ge_down"
    else:
        v = -(k * (L2C - L2E)) - S + Rm
        lem = "log_le_down"
    vr = rnd_dn(v) if lower else rnd_up(v)
    # side conditions (exact): |x'| < 1, q relation
    if up:
        rel = Fr(2) ** k * (1 - xp)
    else:
        rel = (1 - xp) / Fr(2) ** k
    if lower:
        assert rel <= q
    else:
        assert q <= rel
    simp = "(by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)"
    if lower:
        term = f"({lem} (x := {R(xp)}) {k} {n} (by norm_num) (by norm_num) {simp})"
    else:
        term = f"({lem} (x := {R(xp)}) {k} {n} (by norm_num) (by norm_num) (by norm_num) {simp})"
    return vr, term


# ------------------------------------------------------------------ dugumler
class Node:
    prec = 0

    def __add__(self, o):
        return Op("add", self, wrap(o))

    def __radd__(self, o):
        return Op("add", wrap(o), self)

    def __sub__(self, o):
        return Op("sub", self, wrap(o))

    def __rsub__(self, o):
        return Op("sub", wrap(o), self)

    def __mul__(self, o):
        return Op("mul", self, wrap(o))

    def __rmul__(self, o):
        return Op("mul", wrap(o), self)

    def __truediv__(self, o):
        return Op("div", self, wrap(o))

    def __rtruediv__(self, o):
        return Op("div", wrap(o), self)

    def __neg__(self):
        return Op("neg", self)

    def __pow__(self, n):
        assert isinstance(n, int) and n >= 1
        return Op("pow", self, n=n)

    def needsI(self):
        return False


def wrap(o):
    if isinstance(o, Node):
        return o
    return Rat(Fr(o))


class Rat(Node):
    def __init__(self, q):
        self.q = Fr(q)

    def lean(self):
        return R(self.q)

    def arb(self, env):
        return A(self.q)


class Atom(Node):
    """Transcendental atom with a hand-proved Enc theorem."""

    def __init__(self, lean_expr, thm, lo, hi, arbf):
        self.le, self.thm, self.lo, self.hi, self.arbf = lean_expr, thm, Fr(lo), Fr(hi), arbf

    def lean(self):
        return self.le

    def arb(self, env):
        return self.arbf()


class Var(Node):
    """Field of the input structure `I : Inputs`; bounds from `hI`."""

    def __init__(self, field, lo, hi):
        self.f, self.lo, self.hi = field, Fr(lo), Fr(hi)

    def lean(self):
        return f"I.{self.f}"

    def arb(self, env):
        return env["vars"][self.f]

    def needsI(self):
        return True


class Param(Node):
    def __init__(self, name):
        self.name = name

    def lean(self):
        return self.name

    def arb(self, env):
        return env["params"][self.name]


class Def(Node):
    """Named Lean definition. Reference prints `name` or `(name I)`."""

    def __init__(self, name, expr, doc=""):
        self.name, self.expr, self.doc = name, wrap(expr), doc
        self.lo = self.hi = None
        self._needs = self.expr.needsI()

    def needsI(self):
        return self._needs

    def lean(self):
        return f"({self.name} I)" if self._needs else self.name

    def arb(self, env):
        key = ("def", self.name)
        if key not in env["memo"]:
            env["memo"][key] = self.expr.arb(env)
        return env["memo"][key]

    def thm_term(self):
        return f"(enc_{self.name} I hI)" if self._needs else f"enc_{self.name}"


class Fn:
    """Named Lean function of real parameters (optionally also of I)."""

    def __init__(self, name, params, body_builder, doc="", usesI=False):
        self.name, self.params, self.doc, self.usesI = name, params, doc, usesI
        self.pnodes = [Param(p) for p in params]
        self.body = body_builder(*self.pnodes)

    def __call__(self, *args):
        return App(self, [wrap(a) for a in args])


class App(Node):
    def __init__(self, fn, args):
        self.fn, self.args = fn, args

    def lean(self):
        a = " ".join(x.lean() for x in self.args)
        return f"({self.fn.name} I {a})" if self.fn.usesI else f"({self.fn.name} {a})"

    def needsI(self):
        return self.fn.usesI or any(x.needsI() for x in self.args)

    def expand(self):
        return subst(self.fn.body, dict(zip(self.fn.params, self.args)))

    def arb(self, env):
        return self.expand().arb(env)


def subst(node, m):
    if isinstance(node, Param):
        return m[node.name]
    if isinstance(node, Op):
        return Op(node.k, *[subst(a, m) for a in node.a], n=node.n)
    if isinstance(node, App):
        return App(node.fn, [subst(a, m) for a in node.args])
    return node


class Op(Node):
    def __init__(self, k, *a, n=None):
        self.k, self.a, self.n = k, a, n

    def needsI(self):
        return any(x.needsI() for x in self.a)

    def lean(self):
        k, a = self.k, self.a
        if k == "add":
            return f"({a[0].lean()} + {a[1].lean()})"
        if k == "sub":
            return f"({a[0].lean()} - {a[1].lean()})"
        if k == "mul":
            return f"({a[0].lean()} * {a[1].lean()})"
        if k == "div":
            return f"({a[0].lean()} / {a[1].lean()})"
        if k == "neg":
            return f"(-{a[0].lean()})"
        if k == "pow":
            return f"({a[0].lean()} ^ {self.n})"
        if k == "sqrt":
            return f"(Real.sqrt {a[0].lean()})"
        if k == "log":
            return f"(Real.log {a[0].lean()})"
        if k == "max":
            return f"(max {a[0].lean()} {a[1].lean()})"
        if k == "pos":
            return f"(max 0 {a[0].lean()})"
        if k == "cbrt":
            return f"({a[0].lean()} ^ ((1 : ℝ) / 3))"
        raise ValueError(k)

    def arb(self, env):
        k = self.k
        v = [x.arb(env) for x in self.a]
        if k == "add":
            return v[0] + v[1]
        if k == "sub":
            return v[0] - v[1]
        if k == "mul":
            return v[0] * v[1]
        if k == "div":
            return v[0] / v[1]
        if k == "neg":
            return -v[0]
        if k == "pow":
            return v[0] ** self.n
        if k == "sqrt":
            return v[0].sqrt()
        if k == "log":
            return v[0].log()
        if k == "max":
            return v[0] if v[0] > v[1] else (v[1] if v[1] > v[0] else arb.union(v[0], v[1]))
        if k == "pos":
            z = arb(0)
            if v[0] < 0:
                return z
            if v[0] > 0:
                return v[0]
            return arb.union(z, v[0])
        if k == "cbrt":
            return v[0].root(3)
        raise ValueError(k)


def sqrt(x):
    return Op("sqrt", wrap(x))


def log(x):
    return Op("log", wrap(x))


def mx(x, y):
    return Op("max", wrap(x), wrap(y))


def pos(x):
    return Op("pos", wrap(x))


def cbrt(x):
    return Op("cbrt", wrap(x))


# ------------------------------------------------------------------ Enc ispati uretimi
class Prover:
    def __init__(self):
        self.lines = []
        self.cnt = 0
        self.memo = {}

    def new(self):
        self.cnt += 1
        return f"h{self.cnt}"

    def have(self, node, lo, hi, proof):
        h = self.new()
        self.lines.append(f"  have {h} : Enc {node.lean()} {R(lo)} {R(hi)} := {proof}")
        return h

    def enc(self, node):
        """returns (lo, hi, term)"""
        key = id(node)
        if key in self.memo and self.memo[key][0] is node:
            return self.memo[key][1]
        r = self._enc(node)
        self.memo[key] = (node, r)   # keep a reference: ids of live nodes are unique
        return r

    def _enc(self, node):
        NN = "(by norm_num)"
        if isinstance(node, Rat):
            h = self.have(node, node.q, node.q, "Enc.lit _")
            return node.q, node.q, h
        if isinstance(node, Atom):
            return node.lo, node.hi, node.thm
        if isinstance(node, Var):
            return node.lo, node.hi, f"hI.{node.f}"
        if isinstance(node, Def):
            assert node.lo is not None, node.name
            return node.lo, node.hi, node.thm_term()
        if isinstance(node, App):
            body = node.expand()
            lo, hi, t = self.enc(body)
            h = self.new()
            self.lines.append(f"  have {h} : Enc {node.lean()} {R(lo)} {R(hi)} := {t}")
            return lo, hi, h
        assert isinstance(node, Op)
        k = node.k
        if k in ("add", "sub", "mul", "div"):
            a, b, ta = self.enc(node.a[0])
            c, d, tc = self.enc(node.a[1])
            if k == "add":
                lo, hi = rnd_dn(a + c), rnd_up(b + d)
                pf = f"Enc.add {ta} {tc} {NN} {NN}"
            elif k == "sub":
                lo, hi = rnd_dn(a - d), rnd_up(b - c)
                pf = f"Enc.sub {ta} {tc} {NN} {NN}"
            elif k == "mul":
                if a >= 0 and c >= 0:
                    lo, hi = rnd_dn(a * c), rnd_up(b * d)
                    pf = f"Enc.mul_nn {ta} {tc} {NN} {NN} {NN} {NN}"
                elif a >= 0 and d <= 0:
                    lo, hi = rnd_dn(b * c), rnd_up(a * d)
                    pf = f"Enc.mul_nn_np {ta} {tc} {NN} {NN} {NN} {NN}"
                elif a >= 0 and c < 0 < d:
                    lo, hi = rnd_dn(b * c), rnd_up(b * d)
                    pf = f"Enc.mul_nn_mixed {ta} {tc} {NN} {NN} {NN} {NN} {NN}"
                else:
                    raise ValueError(f"mul signs {node.lean()} [{a},{b}] [{c},{d}]")
            else:
                assert c > 0, node.lean()
                if a >= 0:
                    lo, hi = rnd_dn(a / d), rnd_up(b / c)
                    pf = f"Enc.div_nn {ta} {tc} {NN} {NN} {NN} {NN}"
                elif b <= 0:
                    lo, hi = rnd_dn(a / c), rnd_up(b / d)
                    pf = f"Enc.div_np {ta} {tc} {NN} {NN} {NN} {NN}"
                else:
                    raise ValueError("div sign")
            return lo, hi, self.have(node, lo, hi, pf)
        a, b, ta = self.enc(node.a[0])
        if k == "neg":
            lo, hi = -b, -a
            return lo, hi, self.have(node, lo, hi, f"Enc.neg {ta} {NN} {NN}")
        if k == "pow":
            assert a >= 0
            lo, hi = rnd_dn(a ** node.n), rnd_up(b ** node.n)
            return lo, hi, self.have(node, lo, hi, f"Enc.pow_nn {ta} {NN} {node.n} {NN} {NN}")
        if k == "sqrt":
            assert a >= 0
            lo, hi = sqrt_dn(a), sqrt_up(b)
            return lo, hi, self.have(node, lo, hi, f"Enc.sqrt {ta} {NN} {NN} {NN} {NN}")
        if k == "cbrt":
            assert a >= 0
            lo, hi = cbrt_dn(a), cbrt_up(b)
            return lo, hi, self.have(node, lo, hi, f"Enc.cbrt {ta} {NN} {NN} {NN} {NN}")
        if k == "log":
            assert a > 0, node.lean()
            lo, tl = log_cert(a, True)
            hi, tu = log_cert(b, False)
            return lo, hi, self.have(node, lo, hi, f"Enc.log {ta} {NN} {tl} {tu}")
        if k == "max":
            c, d, tc = self.enc(node.a[1])
            assert a >= c, "max: lower bound taken from the first argument"
            lo, hi = a, max(b, d)
            return lo, hi, self.have(node, lo, hi, f"Enc.emax {ta} {tc} {NN} {NN} {NN}")
        if k == "pos":
            if b <= 0:
                return 0, 0, self.have(node, 0, 0, f"Enc.pos_of_nonpos {ta} {NN}")
            assert a >= 0
            return a, b, self.have(node, a, b, f"Enc.pos_of_nonneg {ta} {NN}")
        raise ValueError(k)


def arb_fr(x):
    """Exact Fraction of an exact arb point (e.g. x.upper())."""
    m, e = x.man_exp()
    m, e = int(m), int(e)
    return Fr(m * 2 ** e) if e >= 0 else Fr(m, 2 ** (-e))
