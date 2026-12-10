import numpy as np, sys
rng=np.random.default_rng(int(sys.argv[3]) if len(sys.argv)>3 else 0)
def score(A, th):
    # exact-ish: th dense grid on [0,1); A small ints
    n=len(A); X=np.outer(th,A)%1.0; X.sort(axis=1)
    X2=np.concatenate([X,X+1],axis=1); best=np.ones(len(th),int)
    for w in range(2,n+1):
        ok=((X2[:,w-1:w-1+n]-X2[:,:n])<1.0/n-1e-12).any(axis=1)
        if not ok.any(): break
        best[ok]=w
    return best.min()
n=int(sys.argv[1]); N=int(sys.argv[2])
th=np.arange(1,200000)/200000.0 + 0.37/200000
A=sorted(rng.choice(N,size=n,replace=False)); s=score(np.array(A),th)
for it in range(1500):
    B=list(A); i=rng.integers(n); 
    v=int(rng.integers(N))
    if v in B: continue
    B[i]=v; B.sort()
    t=score(np.array(B),th)
    if t>=s:
        A,s=B,t
print(n,N,s,A,flush=True)
