#!/usr/bin/env python3
"""Exact verification of the numerical statements used in the manuscript.

Every number is a Python integer or a Fraction.  Real numbers are enclosed in intervals whose end
points are integers divided by S = 2^224; every operation rounds outwards.  There is no floating
point number and no use of the operator "/" in this file (both facts are checked by the program).

    python3 -I verify.py                normal run, exit code 0
    python3 -I verify.py --force-fail   one datum is damaged in every layer; every layer must then
                                        report a failure; exit code 1

Layers (section numbers refer to MANUSCRIPT.pdf)
  1  interval arithmetic: known values
  2  energy: the definition (1.1) of E_N against the Zak energy (2.2), d = 3, 5
  3  dimensions 1 and 3: nonvanishing and minimality (Proposition 6.1)
  4  odd d = 5, ..., 19: Theorems A, B, C with rational windows
  5  odd d >= 21: quasi-mode, spectral gap, Theorem B
  6  odd d >= 21: Theorem A and the eight-point patch of Theorem C
  7  the patch with 147456 points and 295680 edges, Theorem D
  8  the same table inside the Lean source
"""
import ast
import json
import re
import sys
from fractions import Fraction as Fr
from functools import lru_cache
from math import comb, factorial, isqrt
from pathlib import Path

HERE = Path(__file__).resolve().parent
BITS = 224
S = 1 << BITS


# ---------------------------------------------------------------- intervals
class Iv:
    """closed interval [lo/S, hi/S]"""
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi):
        assert lo <= hi
        self.lo, self.hi = lo, hi

    def __add__(a, b):
        b = iv(b)
        return Iv(a.lo + b.lo, a.hi + b.hi)
    __radd__ = __add__

    def __neg__(a):
        return Iv(-a.hi, -a.lo)

    def __sub__(a, b):
        b = iv(b)
        return Iv(a.lo - b.hi, a.hi - b.lo)

    def __rsub__(a, b):
        return iv(b) - a

    def __mul__(a, b):
        b = iv(b)
        p = (a.lo * b.lo, a.lo * b.hi, a.hi * b.lo, a.hi * b.hi)
        return Iv(min(p) >> BITS, -(-max(p) >> BITS))
    __rmul__ = __mul__

    def sq(a):
        l, h = a.lo * a.lo, a.hi * a.hi
        low = 0 if a.lo <= 0 <= a.hi else min(l, h)
        return Iv(low >> BITS, -(-max(l, h) >> BITS))

    def inv(a):
        assert a.lo > 0
        return Iv(S * S // a.hi, -(-S * S // a.lo))

    def abs(a):
        return Iv(0 if a.lo <= 0 <= a.hi else min(abs(a.lo), abs(a.hi)), max(abs(a.lo), abs(a.hi)))

    def root(a):
        assert a.lo >= 0
        return Iv(isqrt(a.lo << BITS), isqrt(a.hi << BITS) + 1)


def iv(x):
    if type(x) is Iv:
        return x
    if type(x) is int:
        return Iv(x << BITS, x << BITS)
    f = Fr(x)
    n = f.numerator << BITS
    return Iv(n // f.denominator, -(-n // f.denominator))


def pm(x):
    """[-x, x]"""
    h = iv(x).hi
    return Iv(-h, h)


def hull(a, b):
    a, b = iv(a), iv(b)
    return Iv(min(a.lo, b.lo), max(a.hi, b.hi))


def less(a, b):
    """certainly a < b"""
    return iv(a).hi < iv(b).lo


def power(a, n):
    r = iv(1)
    for _ in range(n):
        r = r * a
    return r


def dec(n, digits=12):
    """decimal text of n/S rounded towards minus infinity"""
    q = n * 10**digits >> BITS
    s = str(abs(q)).zfill(digits + 1)
    return ("-" if q < 0 else "") + s[:-digits] + "." + s[-digits:]


def arctan_inv(n):
    s = sum((iv(Fr((-1)**k, (2 * k + 1) * n**(2 * k + 1))) for k in range(60)), iv(0))
    return s + pm(Fr(1, 121 * n**121))


PI = 16 * arctan_inv(5) - 4 * arctan_inv(239)


def exp(x):
    """exponential: x/2^k has modulus at most 1/2^10, Taylor polynomial of degree 24, k squarings"""
    x = iv(x)
    m = max(abs(x.lo), abs(x.hi))
    k = 0
    while m >> k > S >> 10:
        k += 1
    y = Iv(x.lo >> k, -(-x.hi >> k))
    s = iv(1)
    for j in range(24, 0, -1):
        s = 1 + s * y * Fr(1, j)
    s = s + pm(Fr(1, 2**250))
    for _ in range(k):
        s = s.sq()
    return s


@lru_cache(maxsize=None)
def cis(k, n):
    """(cos, sin) of 2 pi k / n"""
    k = (k + n // 2) % n - n // 2
    x = PI * Fr(2 * k, n)
    y = x.sq()
    c = s = iv(1)
    for j in range(40, 0, -1):
        c = 1 - c * y * Fr(1, 2 * j * (2 * j - 1))
        s = 1 - s * y * Fr(1, 2 * j * (2 * j + 1))
    e = pm(Fr(4**82, factorial(82)))
    return c + e, x * s + e


def mul(a, b):
    return a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]


def bar(a):
    return a[0], -a[1]


def link(a, b):
    """conj(a) b"""
    return mul(bar(a), b)


def unit(x, y):
    n = (iv(x).sq() + iv(y).sq()).root().inv()
    return x * n, y * n


def cayley(p, q):
    """(p + i q)^2 / (p^2 + q^2)"""
    m = p * p + q * q
    assert m > 0
    return iv(Fr(p * p - q * q, m)), iv(Fr(2 * p * q, m))


# ---------------------------------------------------------------- bookkeeping
BAD = []
COUNT = [0]
PLANT = [False]
LAYER = [0]


def check(ok, text):
    COUNT[0] += 1
    if not ok:
        BAD.append((LAYER[0], text))
        if not PLANT[0]:
            print("  FAIL", text)


def say(*args):
    if not PLANT[0]:
        print(*args)


def data(name):
    return json.loads(HERE.joinpath("data", name).read_text(encoding="ascii"))


# ---------------------------------------------------------------- layer 1
def layer1():
    a = 3 if not PLANT[0] else 4
    check(less("3.14159265358979323846264338327950288419716939937510", PI)
          and less(PI, "3.14159265358979323846264338327950288419716939937511"), "pi")
    e = exp(1)
    check(less("2.71828182845904523536028747135266249775724709369995", e)
          and less(e, "2.71828182845904523536028747135266249775724709369996"), "e")
    check(all((cis(k, 12)[0].sq() + cis(k, 12)[1].sq() - 1).abs().hi < S >> 190 for k in range(12)),
          "sin^2 + cos^2")
    check(abs((cis(1, 12)[1] - Fr(1, 2)).hi) < S >> 190, "sin(pi/6)")
    check(less((exp(PI * -10) * exp(PI * 10) - 1).abs(), Fr(1, 10**40)), "exp(x) exp(-x)")
    check(less((iv(a).root().sq() - 3).abs(), Fr(1, 10**50)), "square root")


# ---------------------------------------------------------------- the finite problem
def ground_state(d):
    """Enclosure of the positive ground vector of G_N, N = d^2, g(0) = 1.

    On even vectors the eigenvalue equation is a three-term recursion on 0..M, M = (N-1) div 2, and
    r_j = g(j)/g(j-1) satisfies r_M = 1/(a_M - 1 - t), r_j = 1/(a_j - t - r_(j+1)) and
    2 - t = 2 r_1, with a_j = 4 - 2 cos(2 pi j / N).  As long as all denominators are positive,
    2 - t - 2 r_1 decreases in t, and a zero gives a positive eigenvector, hence the ground state."""
    N = d * d
    M = N // 2
    a = [4 - 2 * cis(j, N)[0] for j in range(M + 1)]
    a[M] = a[M] - 1
    mid = [(x.lo + x.hi) // 2 for x in a]

    def sign(t):
        r = 0
        for j in range(M, 0, -1):
            v = mid[j] - t - r
            if v <= 0:
                return -1
            r = S * S // v
        return 1 if 2 * S - t - 2 * r > 0 else -1
    lo, hi = 0, 2 * S
    while hi - lo > 1:
        t = (lo + hi) // 2
        if sign(t) > 0:
            lo = t
        else:
            hi = t
    lo, hi = lo - (S >> 150), hi + (S >> 150)

    def ratios(t):
        r = [None] * (M + 2)
        r[M + 1] = iv(0)
        for j in range(M, 0, -1):
            r[j] = (a[j] - t - r[j + 1]).inv()          # inv() asserts a positive denominator
        return r
    left, right = Iv(lo, lo), Iv(hi, hi)
    check(less(0, 2 - left - 2 * ratios(left)[1]) and less(2 - right - 2 * ratios(right)[1], 0),
          "ground state bracket d=%d" % d)
    r = ratios(Iv(lo, hi))
    g = [iv(1)]
    for j in range(1, M + 1):
        g.append(g[-1] * r[j])
    return g + g[:0:-1], Iv(lo, hi)


@lru_cache(maxsize=None)
def zak_state(d):
    """sum_b exp(2 pi i q b / d) g(b d + r); the normalisation 1/sqrt(d) is irrelevant here."""
    g, _ = ground_state(d)
    out = {}
    for q in range(d):
        for r in range(d):
            re = im = iv(0)
            for b in range(d):
                c = cis(q * b, d)
                re = re + g[b * d + r] * c[0]
                im = im + g[b * d + r] * c[1]
            out[q, r] = re, im
    return out


@lru_cache(maxsize=None)
def edges(d):
    """((q,r), (q',r'), factor): the energy is the sum of |factor X(q',r') - X(q,r)|^2"""
    out = []
    for q in range(d):
        for r in range(d):
            out.append(((q, r), (q, (r + 1) % d), cis(-q, d) if r == d - 1 else (iv(1), iv(0))))
            out.append(((q, r), ((q + 1) % d, r), cis(r, d * d)))
    return out


def zak_energy(d, X):
    """energy and torques; the torque at x is the sum of Im(conj X_x f X_y) over the neighbours"""
    total = iv(0)
    torque = {x: iv(0) for x in X}
    diag = {x: iv(0) for x in X}
    for x, y, f in edges(d):
        re, im = mul(link(X[x], X[y]), f)
        total = total + 2 - 2 * re
        torque[x] = torque[x] + im
        torque[y] = torque[y] - im
        diag[x] = diag[x] + re
        diag[y] = diag[y] + re
    return total, torque, diag


def gauss_zak(d, q, r):
    """Zak transform of exp(-pi x^2) at (x, y) = (r/d, -q/d); 13 terms, tail below 10^-50"""
    re = im = iv(0)
    for m in range(-6, 7):
        w = exp(PI * -Fr((r - m * d)**2, d * d))
        c = cis(-q * m, d)
        re = re + w * c[0]
        im = im + w * c[1]
    return re + pm(Fr(1, 10**40)), im + pm(Fr(1, 10**40))


# ---------------------------------------------------------------- layer 2
def layer2():
    for d in (3, 5):
        N = d * d
        Z = zak_state(d)
        W = {x: unit(*z) for x, z in Z.items()}
        # f(b d + r) = d^(-1/2) sum_x exp(2 pi i b x / d) d^(-1) W(-x, r)
        f = []
        for j in range(N):
            b, r = j // d, j % d
            re = im = iv(0)
            for x in range(d):
                u = mul(cis(b * x, d), W[-x % d, r])
                re, im = re + u[0], im + u[1]
            f.append((re, im))                          # times d^(3/2)
        F = []
        for k in range(N):
            re = im = iv(0)
            for j in range(N):
                u = mul(cis(j * k, N), f[j])
                re, im = re + u[0], im + u[1]
            F.append((re * Fr(1, d), im * Fr(1, d)))
        if PLANT[0]:
            F[1] = F[1][0] + 1, F[1][1]
        E = iv(0)
        for v in (f, F):
            for j in range(N):
                a, b = v[j], v[(j + 1) % N]
                E = E + (a[0] - b[0]).sq() + (a[1] - b[1]).sq()
        E = E * Fr(1, d)                                # d^2 E_N(f)
        A = zak_energy(d, W)[0]
        say("  d=%d: d^2 E_N from the definition %s, Zak energy %s" % (d, dec(E.lo), dec(A.lo)))
        check(less((E - A).abs(), Fr(1, 10**40)), "energy identity d=%d" % d)


# ---------------------------------------------------------------- layer 3
def axis_points(d):
    """points of the d x d square fixed by one of the four reflections of the array"""
    return [(q, r) for q in range(d) for r in range(d)
            if q == 0 or r == 0 or (q - r) % d == 0 or (q + r) % d == 0]


def layer3():
    check(3 * 3 == len(axis_points(3)), "d=3: every point lies on a reflection axis")
    # d = 1: N = 1, both differences vanish, the energy is 0 for every window, Z g = g(0) > 0
    d = 3
    Z = zak_state(d)
    check(all(less(0, z[0].sq() + z[1].sq()) for z in Z.values()), "d=3: no zero")
    W = {x: unit(*z) for x, z in Z.items()}
    A, torque, diag = zak_energy(d, W)
    check(all(t.lo <= 0 <= t.hi and t.hi - t.lo < S >> 100 for t in torque.values()), "d=3: torques")
    # B = diag(b) - H; the array energy difference is X* B X.  Eliminate 8 of the 9 variables.
    pts = sorted(W)[1:]
    if PLANT[0]:
        diag[pts[0]] = diag[pts[0]] - 2
    B = {(x, y): (diag[x] if x == y else iv(0), iv(0)) for x in pts for y in pts}
    for x, y, f in edges(d):
        if x in pts and y in pts:
            B[x, y] = -f[0], -f[1]
            B[y, x] = bar(B[x, y])
    piv = []
    for i, x in enumerate(pts):
        p = B[x, x][0]
        piv.append(p)
        if p.lo <= 0:
            break
        w = p.inv()
        for u in pts[i + 1:]:
            for v in pts[i + 1:]:
                c = mul(B[u, x], B[x, v])
                B[u, v] = B[u, v][0] - c[0] * w, B[u, v][1] - c[1] * w
    check(len(piv) == 8 and all(less(Fr(35, 100), p) for p in piv), "d=3: positive pivots")
    say("  d=3: A_3 =", dec(A.lo), " smallest pivot", dec(min(p.lo for p in piv)))


# ---------------------------------------------------------------- layer 4
DIMS = (5, 7, 9, 11, 13, 15, 17, 19)
GAPS = {5: "0.040073", 7: "0.052357", 9: "0.056794", 11: "0.058911", 13: "0.060092",
        15: "0.060818", 17: "0.061296", 19: "0.061627"}


def layer4():
    windows = data("windows_d5_19.json")
    for d in DIMS:
        Z = zak_state(d)
        check(all(less(0, z[0].sq() + z[1].sq()) for z in Z.values()), "nonvanishing d=%d" % d)
        W = {x: unit(*z) for x, z in Z.items()}
        A, torque, _ = zak_energy(d, W)
        # Theorem B: distance to the phase of the Gaussian Zak transform
        worst = 0
        for (q, r), w in W.items():
            u = unit(*gauss_zak(d, q, r))
            worst = max(worst, ((w[0] - u[0]).sq() + (w[1] - u[1]).sq()).hi)
        dist = Iv(0, worst).root() * (d * d)
        check(less(dist, "0.3968"), "Theorem B d=%d" % d)
        # Theorem A: the point (m, n) = ((d+3)/2, (d+1)/2), that is q = -n, r = m
        t = torque[-((d + 1) // 2) % d, (d + 3) // 2]
        check(less(Fr(1, 8), t), "Theorem A d=%d" % d)
        # Theorem C: rational window
        rows = windows[str(d)]
        check(len(rows) == d * d and all(type(a) is int and type(b) is int for a, b in rows), "data")
        X = {(q, r): cayley(*rows[q * d + r]) for q in range(d) for r in range(d)}
        if PLANT[0]:
            X[0, 0] = -X[0, 0][0], -X[0, 0][1]
        E = zak_energy(d, X)[0]
        gap = A - E
        check(less(GAPS[d], gap) and less(Fr(1, 25), gap), "Theorem C d=%d" % d)
        say("  d=%2d: A_d(f_d)=%s gap>=%s torque>=%s  d^2 max|W-U|<=%s"
            % (d, dec(A.lo, 8), dec(gap.lo, 8), dec(t.lo, 8), dec(dist.hi, 8)))


# ---------------------------------------------------------------- polynomials in y
def padd(*ps):
    v = [sum((p[j] for p in ps if j < len(p)), Fr(0)) for j in range(max(len(p) for p in ps))]
    while v and v[-1] == 0:
        v.pop()
    return v


def pscale(p, c):
    return [Fr(c) * a for a in p]


def shift_op(p, n=1):
    """(L^n p)(y), L p = 2 p' - y p: translation by h acts on p(y) exp(-y^2/4) as exp(b L)"""
    for _ in range(n):
        p = padd([2 * i * c for i, c in enumerate(p)][1:] or [Fr(0)], [Fr(0)] + pscale(p, -1))
    return p


def ypow(p, n):
    return [Fr(0)] * n + list(p)


def wave(p, k):
    """coefficient of b^(2k) in the operator 4 - 2 cos(b y) - exp(b L) - exp(-b L)"""
    return pscale(padd(pscale(ypow(p, 2 * k), (-1)**k), shift_op(p, 2 * k)), Fr(-2, factorial(2 * k)))


def normal_sq(p):
    """E p(Y)^2 for a standard normal Y; also checks the hypotheses of Lemma 4.2"""
    check(len(p) <= 11 and sum(abs(c) for c in p) <= 10**8, "Lemma 4.2 hypotheses")
    m = [1]
    for i in range(1, 12):
        m.append((2 * i - 1) * m[-1])
    return sum((a * b * m[(i + j) // 2] for i, a in enumerate(p) for j, b in enumerate(p)
                if (i + j) % 2 == 0), Fr(0))


def sample_norm(p):
    """upper bound of d^(-1/2) times the norm of the periodised samples, d >= 21 (Lemma 4.2)"""
    return (iv(normal_sq(p)) * iv(2).root().inv() + Fr(1, 10**50)).root()


D0 = 21
T0 = Fr(1, D0 * D0)
KMAX = 12


@lru_cache(maxsize=None)
def theta():
    """c and a_0, ..., a_12 with c S(z) = exp(-pi z^2/2) sum_j (-1)^j e_j sinh((2j+1) pi z),
    e_j = exp(-pi (2j+1)^2/4), S(z) = z sum_k a_k z^(4k)"""
    J = 13
    e = [exp(PI * -Fr((2 * j + 1)**2, 4)) for j in range(J)]
    top = 4 * KMAX + 1
    h = {}
    for n in range(1, top + 1, 2):
        s = iv(0)
        for j in range(J):
            s = s + e[j] * ((-1)**j * (2 * j + 1)**n)
        # j >= 13: exp(-pi (2j+1)^2/4) (pi (2j+1))^n / n! <= exp(-pi (2j+1)^2/4 + pi (2j+1))
        h[n] = s * power(PI, n) * Fr(1, factorial(n)) + pm(Fr(1, 10**150))
    c = h[1]
    a = []
    for m in range(0, 2 * KMAX + 1):
        s = iv(0)
        for i in range(m + 1):
            s = s + h[2 * (m - i) + 1] * power(PI, i) * Fr((-1)**i, 2**i * factorial(i))
        s = s * c.inv()
        if m % 2:
            check(s.lo <= 0 <= s.hi and s.hi - s.lo < S >> 40, "coefficient of z^%d vanishes" % (2 * m + 1))
        else:
            a.append(s)
    return c, a


TAIL_D = Fr(1, 10**14)          # sum over k >= 13 of |a_k| u^(2k), u <= 1/2, |a_k| <= 10^8/16^k
TAIL_N = Fr(1, 10**7)           # the same for the numerator of K


def layer5():
    c, a = theta()
    say("  c=%s  a_1=%s  a_2=%s" % (dec(c.lo), dec(a[1].lo), dec(a[2].lo)))
    # |S(z)/z| <= exp(6 pi)/(2 c) on |z| = 2, hence |a_k| <= 10^8/16^k; this uses the sum of the
    # exp(-pi (j - 3/2)^2), j >= 0; the terms j >= 9 are below exp(-56 pi) + exp(-57 pi) + ... < 10^-50
    edge = sum((exp(PI * -Fr((2 * j - 3)**2, 4)) for j in range(9)), iv(Fr(1, 10**50)))
    check(less(edge, 1), "sum over j of exp(-pi (j - 3/2)^2) < 1 in the Cauchy estimate")
    check(less(power(exp(PI), 6), 2 * 10**8) and less(1, c) and less(a[1], 0), "Cauchy bound for a_k")
    # terms 10^8/64^k and 10^8 (4k+3)^4/(16^k 4^(k-1)), k >= 13, ratio of consecutive terms < 1/2
    check(Fr(2 * 10**8, 64**13) < TAIL_D and Fr(2 * 10**8 * 55**4, 16**13 * 4**12) < TAIL_N, "tails")
    # Lemma 4.2: shells of the Poisson sum
    check(less(2 * 8 * 10**16 * 2**20 * (1 + 654729075 + (3 * D0)**20) * 10**50,
               exp(PI * Fr(D0 * D0, 2))), "Lemma 4.2")
    # quasi-mode
    Q = pscale([3, 0, -6, 0, 1], Fr(1, 96))
    if PLANT[0]:
        Q[0] += Fr(1, 96)
    one = [Fr(1)]
    check(padd(wave(one, 1), [Fr(-2)]) == [], "order b^2")
    check(padd(wave(one, 2), wave(Q, 1), pscale(Q, -2), [Fr(1, 2)]) == [], "order b^4")
    R = padd(wave(one, 3), wave(Q, 2), pscale(Q, Fr(1, 2)))
    check(R == pscale([-297, 0, 852, 0, -282, 0, 28, 0, -1], Fr(1, 576)), "order b^6")
    main = power(PI, 3) * sample_norm(R)
    rest = power(PI, 4) * T0 * (
        (sample_norm(ypow(one, 8)) + sample_norm(shift_op(one, 8))) * Fr(2, factorial(8))
        + (sample_norm(ypow(Q, 6)) + sample_norm(shift_op(Q, 6))) * Fr(2, factorial(6)))
    C = main + rest
    # spectral gap
    P2 = [Fr(-1), Fr(0), Fr(1)]
    check(normal_sq(shift_op(P2)) == 10 and normal_sq(P2) == 2, "second Hermite vector")
    small = Fr(1, 10**40)
    ray = 2 * PI * (10 + small) * iv(Fr(2) - small).inv()
    four = 4 * D0 * D0 * cis(1, 2 * D0)[1].sq()
    gamma = four - 2 * PI
    check(less(ray, four), "test vector below 4 sin^2(pi/d)")
    say("  residual constant <= %s, gap constant >= %s" % (dec(C.hi, 6), dec(gamma.lo, 6)))
    check(less(C, "18.6234") and less("32.90", gamma), "residual and gap constants")
    # K = Z(q phi)/Z(phi) on the period square, cells in u = |z|^2 <= 1/2
    cells = 64
    im_max = abs_max = 0
    low = None
    for i in range(cells):
        u = hull(Fr(i, 2 * cells), Fr(i + 1, 2 * cells))
        x = PI * u
        n = {-1: u * (power(PI, 4) * u - 4 * power(PI, 3))}
        for k in range(1, KMAX + 1):
            m = 4 * k + 1
            beta = iv(0)
            for j in range(5):
                beta = beta * x + (-1)**j * comb(4, j) * (factorial(m) // factorial(m - j))
            n[k - 1] = a[k] * beta * power(u, 2 * k - 2)
        dd = {k: a[k] * power(u, 2 * k) for k in range(KMAX + 1)}
        s = {}
        for p, v in n.items():
            for k, w in dd.items():
                if p > k:
                    s[p - k] = s.get(p - k, iv(0)) + v * w
                elif p < k:
                    s[k - p] = s.get(k - p, iv(0)) - v * w
        size = sum((v.abs() for v in n.values()), iv(TAIL_N))
        away = sum((dd[k].abs() for k in range(1, KMAX + 1)), iv(TAIL_D))
        dmin = 1 - away
        top = sum((v.abs() for v in s.values()), iv(0)) + size * TAIL_D + (1 + away) * TAIL_N
        im_max = max(im_max, (top * (96 * PI * dmin.sq()).inv()).hi)
        abs_max = max(abs_max, (size * (96 * PI * dmin).inv()).hi)
        # |D| from below: cos 4 theta <= 1, and <= 1 - 2 (u - 1/4)/u^2 for u >= 1/4
        kappa = u.sq() if 4 * i < 2 * cells else u.sq() - 2 * u + Fr(1, 2)
        lowd = 1 - a[1].abs() * kappa - sum((dd[k].abs() for k in range(2, KMAX + 1)), iv(TAIL_D))
        v = (exp(x * -Fr(1, 2)) * lowd).lo
        low = v if low is None else min(low, v)
    im_max, abs_max = iv(0) + Iv(im_max, im_max), Iv(abs_max, abs_max)
    tail = sum((a[j].abs() * T0**(2 * j) for j in range(2, KMAX + 1)), iv(Fr(2 * 10**8, 16**13) * T0**26))
    check(less(tail, Fr(1, 10**10)), "terms k >= 2 of the series at the nearest points")
    near = c * iv(2).root() * exp(PI * -T0 * Fr(1, 4)) * (1 - a[1].abs() * T0**2 - Fr(1, 10**10))
    far = 2 * c * iv(Fr(5, 2)).root() * Iv(low, low)
    say("  |Im K| <= %s, |K| <= %s, |F|/h >= %s (nearest), %s (others)"
        % (dec(im_max.hi, 6), dec(abs_max.hi, 6), dec(near.lo, 6), dec(far.lo, 6)))
    check(less(im_max, "0.10") and less(abs_max, "0.50"), "bounds for K")
    check(less("2.01", near) and less("2.01", far), "lower bound for the Gaussian Zak transform")
    k = iv("18.6234") * (iv("32.90") * iv("2.01")).inv()
    ang = (iv("0.10") + k) * (1 - (iv("0.50") + k) * T0).inv()
    say("  angle(W, U) <= %s / d^2" % dec(ang.hi, 6))
    check(less(ang, "0.3968"), "Theorem B, d >= 21")
    # angle between W (symmetric gauge) and the lattice vortex, |z|^2 <= 13/(2 d^2)
    u = Fr(13, 2) * T0
    higher = sum((a[j].abs() * u**(2 * j - 2) for j in range(2, KMAX + 1)), iv(Fr(2 * 10**8, 16**13) * u**24))
    check(less(higher, Fr(1, 1000)), "terms k >= 2 of the series, divided by u^2")
    w = (a[1].abs() + Fr(1, 1000)) * u**2           # proportional to T^2
    ang2 = iv("0.3968") + w * (1 - w).inv() * (D0 * D0)
    check(less(w * (1 - w).inv() * (D0 * D0), Fr(8, 100)) and less(ang2, Fr(1, 2)),
          "angle to the lattice vortex below 1/(2 d^2)")


# ---------------------------------------------------------------- layer 6
def vortex(P, Q):
    return unit(P, Q)


def layer6():
    T = Fr(1, D0 * D0)
    half = Fr(1, 2)

    def err(P, Q):
        return Fr(0) if abs(P) == abs(Q) else half
    # Theorem A at (P, Q) = (3, 1)
    x = (3, 1)
    tau = iv(0)
    loss = iv(0)
    for y, g in (((5, 1), Q_(x)), ((1, 1), -Q_(x)), ((3, 3), -P_(x)), ((3, -1), P_(x))):
        tau = tau + link(vortex(*x), vortex(*y))[1]
        loss = loss + PI * abs(g) + err(*x) + err(*y)
    exact = iv(Fr(4, 5)).root() - Fr(3, 5) - iv(Fr(1, 65)).root()
    check(less((tau - exact).abs(), Fr(1, 10**50)), "limit torque 2/sqrt5 - 3/5 - 1/sqrt65")
    val = tau - loss * T
    say("  limit torque %s, torque for d>=21 at least %s" % (dec(tau.lo), dec(val.lo, 6)))
    check(less(Fr(1, 8), val), "Theorem A, d >= 21")
    # Theorem C: multiply the array by turn^(+-1) at (+-3,+-1), (+-1,+-3)
    turn = cayley(51, 1) if not PLANT[0] else cayley(51, -1)
    box = [(P, Q) for P in range(-5, 6, 2) for Q in range(-5, 6, 2)]
    sign = {}
    for P, Q in box:
        sign[P, Q] = 0
        if P * P + Q * Q == 10:
            sign[P, Q] = 1 if (P * Q > 0) == (abs(P) == 3) else -1
    gain = mag = shape = second = iv(0)
    count = 0
    for P, Q in box:
        for y, g in (((P + 2, Q), Fr(Q, 2)), ((P, Q + 2), Fr(-P, 2))):
            if y not in sign or not (sign[P, Q] or sign[y]):
                continue
            count += 1
            k = sign[y] - sign[P, Q]
            t = (iv(1), iv(0))
            for _ in range(abs(k)):
                t = mul(t, turn if k > 0 else bar(turn))
            t = t[0] - 1, t[1]
            v = mul(link(vortex(P, Q), vortex(*y)), t)
            gain = gain + 2 * v[0]
            mag = mag - 2 * PI * g * v[1]
            shape = shape + 2 * (err(P, Q) + err(*y)) * v[1].abs()
            ang = PI * abs(g) + err(P, Q) + err(*y)
            second = second + ang.sq() * (t[0].sq() + t[1].sq()).root()
    check(count == 28, "edges at the eight points")
    val = gain - (mag.abs() + shape) * T - second * T**2
    say("  eight-point patch: limit gain %s, gain for d>=21 at least %s" % (dec(gain.lo), dec(val.lo, 6)))
    check(less(Fr(1, 25), val), "Theorem C, d >= 21")


def P_(x):
    return Fr(x[0], 2)


def Q_(x):
    return Fr(x[1], 2)


# ---------------------------------------------------------------- layer 7
HALF = 192
H32 = 1 << 32


@lru_cache(maxsize=None)
def octant():
    """rows i = 0..191 with i entries e < 2^31: the value at (2i+1, 2k+1), k < i, is
    (2^32 + i e)^2 / (2^64 + e^2)"""
    rows = [[int(t) for t in line.split()[1:]] for line in
            HERE.joinpath("data", "patch383_octant.txt").read_text(encoding="ascii").splitlines()
            if line and not line.startswith("#")]
    assert len(rows) == HALF and all(len(r) == i for i, r in enumerate(rows))
    assert all(0 < e < 1 << 31 for r in rows for e in r)
    return rows


def layer7():
    """All 147456 points and all 295680 edges.  A unit number is stored as (x, y, m) = (x+iy)/sqrt(m)."""
    rows = octant()
    scale = 10**40

    def quadrant(i, k):
        if k < i:
            e = rows[i][k]
            return H32 * H32 - e * e, 2 * H32 * e, (H32 * H32 + e * e)**2
        if k == i:
            return 1, 1, 2
        x, y, m = quadrant(k, i)
        return y, x, m
    v = {}
    for i in range(HALF):
        for k in range(HALF):
            P, Q = 2 * i + 1, 2 * k + 1
            x, y, m = quadrant(i, k)
            assert x * x + y * y == m
            v[P, Q] = x, y, m
            v[-P, Q] = -x, y, m
            v[P, -Q] = x, -y, m
            v[-P, -Q] = -x, -y, m
    if PLANT[0]:
        x, y, m = v[3, 1]
        v[3, 1] = -x, -y, m
    check(len(v) == 147456, "points")

    def cosine(a, b):
        """floor of scale * Re(conj a b), error below 1"""
        n = a[0] * b[0] + a[1] * b[1]
        t = isqrt(n * n * scale * scale // (a[2] * b[2]))
        return t if n >= 0 else -t - 1
    total = count = 0
    R = 2 * HALF - 1
    for a in range(-R, R + 1, 2):
        for swap in (False, True):
            prev = None
            for t in range(-R - 2, R + 3, 2):
                pt = (a, t) if swap else (t, a)
                old = (pt[0], pt[1], pt[0]**2 + pt[1]**2)
                new = v.get(pt, old)
                if prev is not None:
                    total += 2 * (cosine(prev[1], new) - cosine(prev[0], old))
                    count += 1
                prev = old, new
    low = total - 2 * count                # each difference of two floors is off by less than 1
    say("  points %d, edges %d, gain >= %s" % (len(v), count, dec((low << BITS) // scale, 20)))
    check(count == 295680, "edges")
    check(low * 10**13 >= 629198067247 * scale, "Theorem D: gain >= 0.0629198067247")


# ---------------------------------------------------------------- layer 8
def layer8():
    text = HERE.joinpath("lean", "FiniteHermiteGabor", "PatchData.lean").read_text(encoding="utf-8")
    body = text[text.index("def rows"):text.index("def nthN")]
    nums = [int(t, 0) for t in re.findall(r"(?m)^  (0x[0-9a-f]+|0)[,\]]", body)]
    rows = [list(r) for r in octant()]
    if PLANT[0]:
        rows[100][7] += 1
    packed = [sum(e << (31 * k) for k, e in enumerate(r)) for r in rows]
    check(nums == packed, "the Lean table equals data/patch383_octant.txt")


# ---------------------------------------------------------------- main
def source_check():
    tree = list(ast.walk(ast.parse(Path(__file__).read_text(encoding="utf-8"))))
    flo = sum(isinstance(t, ast.Constant) and type(t.value) in (float, complex) for t in tree)
    flo += sum(isinstance(t, ast.Name) and t.id in ("float", "complex") and isinstance(t.ctx, ast.Load)
               for t in tree) - 2
    div = sum(isinstance(t, ast.Div) for t in tree)
    return flo, div


LAYERS = [(1, "interval arithmetic", layer1), (2, "energy", layer2), (3, "d = 1, 3", layer3),
          (4, "d = 5..19", layer4), (5, "d >= 21, Theorem B", layer5),
          (6, "d >= 21, Theorems A and C", layer6), (7, "Theorem D", layer7), (8, "Lean table", layer8)]


def main(argv):
    if not __debug__:
        raise RuntimeError("run without -O")
    if argv not in ([], ["--force-fail"]):
        print(__doc__)
        return 2
    PLANT[0] = argv == ["--force-fail"]
    missed = 0
    for num, name, fn in LAYERS:
        LAYER[0] = num
        before = len(BAD)
        if not PLANT[0]:
            print("layer %d: %s" % (num, name))
        fn()
        if PLANT[0]:
            hit = len(BAD) - before
            missed += hit == 0
            print("layer %d: %s: planted error %s" % (num, name, "rejected" if hit else "NOT DETECTED"))
    flo, div = source_check()
    print("CHECKS=%d FloatOps=%d AstDiv=%d BAD=%d" % (COUNT[0], flo, div, len(BAD)))
    if PLANT[0]:
        print("PLANTED=%d REJECTED=%d EXIT=%d" % (len(LAYERS), len(LAYERS) - missed, 3 if missed else 1))
        return 3 if missed else 1
    code = 1 if BAD or flo or div else 0
    print("EXIT=%d" % code)
    return code


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
