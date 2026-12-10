import itertools, sys
from pysat.examples.rc2 import RC2
from pysat.formula import WCNF
G0=[tuple(map(int,s)) for s in "013 014 015 023 024 025 036 037 038 046 047 048 056 057 058 067 068 078 123 124 125 136 137 138 146 147 148 156 157 158 167 168 178 236 237 238 246 247 248 256 257 258 267 268 278 346 347 348 356 357 358 456 457 458".split()]
G1=[tuple(map(int,s)) for s in "013 014 015 023 024 025 026 037 038 046 047 048 056 057 058 067 068 078 123 124 125 126 137 138 146 147 148 156 157 158 167 168 178 234 235 236 247 248 257 258 267 268 278 346 347 348 356 357 358 367 368 456 457 458".split()]
def f(G,S):
    S=sorted(S); pairs=list(itertools.combinations(S,2)); idx={p:i+1 for i,p in enumerate(pairs)}
    w=WCNF()
    for t in G:
        if set(t)<=set(S): w.append([-idx[(t[0],t[1])],-idx[(t[0],t[2])],-idx[(t[1],t[2])]])
    for p in pairs: w.append([idx[p]],weight=1)
    r=RC2(w); m=r.compute(); return len(pairs)-r.cost
for name,G in [('G0',G0),('G1',G1)]:
    F={}
    for k in range(3,10):
        for S in itertools.combinations(range(9),k): F[S]=f(G,S)
    bad=0
    for S,v in F.items():
        k=len(S)
        if k>=4:
            avg=sum(F[tuple(x for x in S if x!=u)] for u in S)//(k-2)
            if avg>v: pass
            if avg!=v: bad+=1
    import collections
    print(name, 'full', F[tuple(range(9))], 'k=8 values', collections.Counter(F[S] for S in F if len(S)==8),'tightness-failures',bad)
    for k in range(4,10):
        fails=[S for S in F if len(S)==k and sum(F[tuple(x for x in S if x!=u)] for u in S)//(k-2)>F[S]]
        print(' k',k,'subsets where averaging is not tight:',len(fails), fails[:3])
