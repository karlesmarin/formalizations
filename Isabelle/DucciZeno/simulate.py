# encaje: standalone check script for this Isabelle entry (standard library only)
# Exact first-click law of the quantum Ducci walk with set memory (model of J. M. Rodriguez Caballero,
# Mathstodon, 14 Dec 2026): ring of length 6 over Z/5, Hadamard couplers, start (1,0,0,0,0,0), all controls -1.
# Integer amplitudes (the 1/sqrt(2) factors are collected as 64^t); prints P(T=t) for t = 1..3.
# Expected output: 1/4, 0, 1/128.  The value P(T=2) = 0 is the theorem proved in Ducci_Zeno.thy;
# the other two values are computed here, not proved.
import itertools
from collections import defaultdict
from fractions import Fraction


def canon(x):
    return min(tuple(x[(i + k) % 6] for i in range(6)) for k in range(6))


def shift(x, eps):
    y = list(x)
    for i in (0, 2, 4):
        y[i] = (x[i] + x[(i + eps[i]) % 6]) % 5
    z = list(y)
    for j in (1, 3, 5):
        z[j] = (y[j] + y[(j + eps[j]) % 6]) % 5
    return tuple(z)


def hadamard_all(st):
    out = defaultdict(int)
    for (x, eps, S), a in st.items():
        for ep in itertools.product((-1, 1), repeat=6):
            s = 1
            for i in range(6):
                if eps[i] == 1 and ep[i] == 1:
                    s = -s
            out[(x, ep, S)] += a * s
    return out


def step(st):
    st = hadamard_all(st)
    click, noclick = defaultdict(int), defaultdict(int)
    for (x, eps, S), a in st.items():
        if a == 0:
            continue
        x2 = shift(x, eps)
        q = canon(x2)
        if q in S:
            click[(x2, eps, S)] += a
        else:
            noclick[(x2, eps, S | {q})] += a
    return click, noclick


def main():
    x0 = (1, 0, 0, 0, 0, 0)
    st = {(x0, (-1,) * 6, frozenset([canon(x0)])): 1}
    for t in range(1, 4):
        click, st = step(st)
        st = {k: v for k, v in st.items() if v}
        print('t=%d  P(T=t) = %s' % (t, Fraction(sum(a * a for a in click.values()), 64 ** t)))


if __name__ == '__main__':
    main()
