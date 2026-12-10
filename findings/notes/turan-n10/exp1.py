from lp import *
degs=[22]*2+[23]*8
A=(2,3,4,5); B=(6,7,8,9)
base={ (0,1,w): (1 if w in A else 0) for w in range(2,10)}
print('LP root with N fixed:', solve(degs, base))
for ka in range(4):
  for kb in range(4):
    f=dict(base); f.update(first_k(A,ka)); f.update(first_k(B,kb))
    print(ka,kb, solve(degs,f), solve(degs,f,integer=True))
