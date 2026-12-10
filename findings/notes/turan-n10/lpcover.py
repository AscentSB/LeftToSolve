import sys
from itertools import combinations
import highspy, numpy as np
Gs=[{frozenset(map(int,t)) for t in l.split(':')[1].split()} for l in open('G9.txt')]
def m(S,G):
    pairs=list(combinations(S,2)); best=0
    tri=[(pairs.index((a,b)),pairs.index((a,c)),pairs.index((b,c))) for a,b,c in combinations(S,3) if frozenset((a,b,c)) in G]
    for msk in range(1<<len(pairs)):
        c=bin(msk).count('1')
        if c<=best: continue
        if all(not(msk>>i&1 and msk>>j&1 and msk>>k&1) for i,j,k in tri): best=c
    return best
kmax=int(sys.argv[1])
for gi,G in enumerate(Gs):
    subs=[S for k in range(2,kmax+1) for S in combinations(range(9),k)]
    cost=[m(S,G) for S in subs]
    pairs=list(combinations(range(9),2))
    h=highspy.Highs(); h.setOptionValue('output_flag',False)
    inf=highspy.kHighsInf
    for c in cost: h.addVar(0,inf); 
    h.changeColsCost(len(cost),np.arange(len(cost),dtype=np.int32),np.array(cost,dtype=float))
    for p in pairs:
        idx=[i for i,S in enumerate(subs) if p[0] in S and p[1] in S]
        h.addRow(1,inf,len(idx),np.array(idx,dtype=np.int32),np.ones(len(idx)))
    h.run(); print('G%d kmax=%d LP bound %.4f'%(gi,kmax,h.getInfo().objective_function_value))
