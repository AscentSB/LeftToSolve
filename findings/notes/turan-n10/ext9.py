import itertools, time, sys
sys.path.insert(0,'.')
from base import run
from pysat.card import CardEnc, EncType
V=range(9)
def extra(T,pool):
    # pair (0,1) codegree not in {3,5}: codeg = sum over c of t(0,1,c)
    lits=[T[tuple(sorted((0,1,c)))] for c in V if c not in (0,1)]
    cl=[]
    # encode codeg in {0,1,2,4,6,7}: forbid exactly 3 and exactly 5 via selector
    s=pool.id('sel')
    # s -> codeg<=2 ; -s -> codeg>=4 and != 5
    for c in CardEnc.atmost(lits,2,vpool=pool,encoding=EncType.seqcounter).clauses: cl.append(c+[-s])
    for c in CardEnc.atleast(lits,4,vpool=pool,encoding=EncType.seqcounter).clauses: cl.append(c+[s])
    s2=pool.id('sel2')
    for c in CardEnc.equals(lits,4,vpool=pool,encoding=EncType.seqcounter).clauses: cl.append(c+[s,-s2])
    for c in CardEnc.atleast(lits,6,vpool=pool,encoding=EncType.seqcounter).clauses: cl.append(c+[s,s2])
    return cl
r,dt,m,T=run(9,54,extra); print('codeg not in {3,5}:',r,round(dt,1))
if r:
    F=[t for t,v in T.items() if m[v-1]>0]; print(F)
