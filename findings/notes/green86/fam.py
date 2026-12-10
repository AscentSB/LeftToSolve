import sys, numpy as np, math
sys.path.insert(0,'.')
from load import minmax
def primerange(a,b):
    import numpy as np
    s=np.ones(b,bool); s[:2]=False
    for i in range(2,int(b**.5)+1):
        if s[i]: s[i*i::i]=False
    return [int(x) for x in np.nonzero(s)[0] if x>=a]
def fams(n):
    m=int(round(n**0.5)); m3=int(round(n**(1/3)))
    out={}
    out['interval']=range(1,n+1)
    rng=np.random.default_rng(n)
    out['random[n^2]']=rng.choice(n*n,size=n,replace=False)+1
    out['gap2 M=m+1']=[x+y*(m+1) for x in range(m) for y in range(m)]
    out['gap2 M=2m-1']=[x+y*(2*m-1) for x in range(m) for y in range(m)]
    out['gap3 M=m3+1']=[x+y*(m3+1)+z*(m3+1)**2*2+z for x in range(m3) for y in range(m3) for z in range(m3)]
    out['squares']=[i*i for i in range(1,n+1)]
    prod=sorted({x*y for x in range(1,3*m) for y in range(1,3*m)})[:n]
    out['products<']=prod
    out['primes']=list(primerange(2,max(100,int(n*math.log(n)*1.5)+100)))[:n]
    # union of APs {k d}: d in D, k<=L
    L=m; D=range(1,m+1)
    out['multiples kd']=sorted({k*d for d in range(m,2*m) for k in range(1,m+1)})[:n]
    out['x^2 + Mx']= [x*x+ (n*n)*y for x in range(m) for y in range(m)]
    return out
for n in [int(a) for a in sys.argv[1:]]:
    for name,A in fams(n).items():
        A=list(A); b,j,Q=minmax(A,trials=int(4e6//n)+2000)
        print(n,len(set(A)),name,b,flush=True)
