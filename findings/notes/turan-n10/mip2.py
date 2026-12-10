import itertools, sys, time
import highspy
import numpy as np

# MIP: maximize |F| for K4^3-free 3-graphs on 10 vertices with optional degree pattern
# and all subset bounds ex(k) for k = 5..9.
n0, n1, n2 = map(int, sys.argv[1:4])
tl = float(sys.argv[4]) if len(sys.argv) > 4 else 600
V = range(10)
trip = list(itertools.combinations(V, 3))
idx = {t: i for i, t in enumerate(trip)}
ex = {9: 54, 8: 36, 7: 23, 6: 14, 5: 7, 4: 3}
h = highspy.Highs()
h.setOptionValue('output_flag', True)
h.setOptionValue('time_limit', tl)
inf = highspy.kHighsInf
for t in trip:
    h.addVar(0, 1)
h.changeColsIntegrality(len(trip), np.arange(len(trip), dtype=np.int32),
                        np.array([highspy.HighsVarType.kInteger] * len(trip)))
h.changeColsCost(len(trip), np.arange(len(trip), dtype=np.int32), np.array([-1.0] * len(trip)))


def row(ts, lo, hi):
    ii = np.array([idx[t] for t in ts], dtype=np.int32)
    h.addRow(lo, hi, len(ii), ii, np.ones(len(ii)))


for k in range(4, 10):
    for S in itertools.combinations(V, k):
        row(list(itertools.combinations(S, 3)), -inf, ex[k])
row(trip, 76, inf)
if n0 + n1 + n2 == 10:
    degs = [22] * n0 + [23] * n1 + [24] * n2
    for v in V:
        row([t for t in trip if v in t], degs[v], degs[v])
fix = sys.argv[5] if len(sys.argv) > 5 else ''
if fix:
    Nset = list(map(int, fix.split(',')))
    for w in V:
        if w in (0, 1): continue
        t = (0, 1, w)
        val = 1 if w in Nset else 0
        row([t], val, val)
t0 = time.time()
h.run()
print('case', (n0, n1, n2), h.getModelStatus(), round(time.time() - t0, 1), flush=True)
