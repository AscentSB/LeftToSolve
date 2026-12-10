import itertools, sys, time
import highspy
import numpy as np

V = range(10)
trip = list(itertools.combinations(V, 3))
idx = {t: i for i, t in enumerate(trip)}
ex = {9: 54, 8: 36, 7: 23, 6: 14, 5: 7, 4: 3}
inf = highspy.kHighsInf


def solve(degs=None, fixed=None, integer=False, tl=60, total=76, subsets=range(4, 10)):
    """fixed: dict triple->0/1. Returns model status string."""
    h = highspy.Highs()
    h.setOptionValue('output_flag', False)
    h.setOptionValue('time_limit', tl)
    for t in trip:
        h.addVar(0, 1)
    if integer:
        h.changeColsIntegrality(len(trip), np.arange(len(trip), dtype=np.int32),
                                np.array([highspy.HighsVarType.kInteger] * len(trip)))

    def row(ts, lo, hi):
        ii = np.array([idx[t] for t in ts], dtype=np.int32)
        h.addRow(lo, hi, len(ii), ii, np.ones(len(ii)))

    for k in subsets:
        for S in itertools.combinations(V, k):
            row(list(itertools.combinations(S, 3)), -inf, ex[k])
    row(trip, total, inf)
    if degs:
        for v in V:
            row([t for t in trip if v in t], degs[v], degs[v])
    if fixed:
        for t, val in fixed.items():
            row([tuple(sorted(t))], val, val)
    h.run()
    st = str(h.getModelStatus()).split('.')[-1]
    info = h.getInfo()
    return st, getattr(info, 'mip_node_count', None)


def first_k(S, k):
    """first k triples of the 4-set S (all k-subsets of the 4 triples are equivalent under Sym(S))."""
    ts = list(itertools.combinations(S, 3))
    return {t: (1 if i < k else 0) for i, t in enumerate(ts)}
