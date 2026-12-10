import numpy as np, sys
rng=np.random.default_rng(1)
Q=(1<<61)-1  # Mersenne prime; use python ints via object? too slow. Use float128-ish trick below.
def maxload_batch(A, js, Qm):
    # theta = j/Qm, points (j*a mod Qm)/Qm exactly via int arithmetic (needs j*a < 2^63)
    A=np.asarray(A,dtype=np.int64); n=len(A)
    X=(js[:,None]*A[None,:])%Qm  # int64
    X.sort(axis=1)
    X2=np.concatenate([X,X[:,:n]+Qm],axis=1)
    w=1; L=Qm/n  # arc length 1/n -> Qm/n in units
    best=np.ones(len(js),dtype=np.int64)
    alive=np.ones(len(js),bool)
    while True:
        w+=1
        if w>n: break
        ok=((X2[:,w-1:w-1+n]-X2[:,:n])<L).any(axis=1)
        best[ok]=w
        if not ok.any(): break
    return best
def minmax(A, trials=20000, B=2000, Qm=None):
    A=np.asarray(sorted(set(int(a) for a in A)),dtype=np.int64)
    mx=int(A.max())
    if Qm is None: Qm=int(min(2**62//max(mx,1), 4*10**12))
    best=10**9; bj=None
    for _ in range(trials//B):
        js=rng.integers(1,Qm,size=B,dtype=np.int64)
        b=maxload_batch(A,js,Qm)
        i=b.argmin()
        if b[i]<best: best=int(b[i]); bj=int(js[i])
    return best, bj, Qm
