def pf(n):
    s=set();p=2
    while p*p<=n:
        while n%p==0: s.add(p); n//=p
        p+=1
    if n>1: s.add(n)
    return s
def isp(n): return n>1 and all(n%p for p in range(2,int(n**.5)+1))
bad=[];mind={}
for t in range(5,3000):
    if not isp(t): continue
    ok=None
    for d in range(3,t,2):
        if all((r-1)%d==0 for r in pf(d*(t-d)+1)): ok=d;break
    mind[t]=ok
    if ok is None: bad.append(t)
print('bad',bad[:20]); print(sorted(set(mind.values()))[:30], max(v for v in mind.values() if v))
