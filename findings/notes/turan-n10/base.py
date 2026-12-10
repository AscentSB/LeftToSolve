import itertools, sys, time
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
def build(n, m, extra=None):
    pool=IDPool(); V=range(n)
    T={t:pool.id(('t',t)) for t in itertools.combinations(V,3)}
    cl=[]
    for K in itertools.combinations(V,4):
        cl.append([-T[t] for t in itertools.combinations(K,3)])
    c=CardEnc.atleast(lits=list(T.values()),bound=m,vpool=pool,encoding=EncType.seqcounter)
    cl+=c.clauses
    if extra: cl+=extra(T,pool)
    return T,pool,cl
def run(n,m,extra=None):
    T,pool,cl=build(n,m,extra); s=Cadical153(bootstrap_with=cl); t=time.time(); r=s.solve(); return r,time.time()-t,(s.get_model() if r else None),T
if __name__=='__main__':
    for n,m in [(7,23),(7,24),(8,36),(8,37),(9,54),(9,55),(10,75),(10,76)]:
        r,dt,_,_=run(n,m); print(n,m,r,round(dt,2),flush=True)
