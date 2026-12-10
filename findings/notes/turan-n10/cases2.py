import itertools, time, sys
sys.path.insert(0, '.')
from base import run
from pysat.card import CardEnc, EncType

args = list(map(int, sys.argv[1:4])); n0, n1, n2 = args
sub = sys.argv[4] if len(sys.argv) > 4 else '98765'
degs = [22] * n0 + [23] * n1 + [24] * n2
ex = {9: 54, 8: 36, 7: 23, 6: 14, 5: 7}


def extra(T, pool):
    cl = []
    if n0 + n1 + n2 == 10:
        for v in range(10):
            lits = [T[t] for t in T if v in t]
            cl += CardEnc.equals(lits, degs[v], vpool=pool, encoding=EncType.seqcounter).clauses
    for k in map(int, sub):
        for S in itertools.combinations(range(10), k):
            lits = [T[t] for t in itertools.combinations(S, 3)]
            cl += CardEnc.atmost(lits, ex[k], vpool=pool, encoding=EncType.seqcounter).clauses
    return cl


r, dt, m, T = run(10, 76, extra)
print(args, sub, r, round(dt, 1), flush=True)
