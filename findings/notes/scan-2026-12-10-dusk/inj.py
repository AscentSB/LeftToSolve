# Check: in a k-window around L=lcm(1..k-1), smooth L+m (m!=0) map injectively to primes q<=k with q | (L+m)/... and v_q(L+m)>v_q(L) (or q=k)
from math import lcm
def primerange(a,b): return [p for p in range(max(a,2),b) if all(p%d for d in range(2,int(p**.5)+1))]
def vq(x,q):
    e=0
    while x%q==0: x//=q; e+=1
    return e
for k in range(21, 41):
    L = 1
    for i in range(1, k): L = lcm(L, i)
    P = list(primerange(2, k + 1))
    def smooth(x):
        for q in P:
            while x % q == 0: x //= q
        return x == 1
    best = 0
    for j in range(k):  # L = n + j, window m in [-j, k-1-j]
        ms = [m for m in range(-j, k - j) if smooth(L + m)]
        used = []
        for m in ms:
            if m == 0: continue
            qs = [q for q in P if (L + m) % (q ** (vq(L,q) + 1)) == 0]
            assert qs, (k, m)
            used.append(qs[0])
        assert len(set(used)) == len(used), (k, j, used)
        best = max(best, len(ms))
    print(k, 'pi', len(P), 'max smooth in window', best)
