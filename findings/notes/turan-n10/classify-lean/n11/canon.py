import itertools
def norm(G): return tuple(sorted(tuple(sorted(t)) for t in G))
def vinv(G,n):
    deg=[0]*n; cod=[[0]*n for _ in range(n)]
    for a,b,c in G:
        for x in (a,b,c): deg[x]+=1
        for x,y in ((a,b),(a,c),(b,c)): cod[x][y]+=1; cod[y][x]+=1
    iv=[(deg[x],tuple(sorted(cod[x][y] for y in range(n) if y!=x))) for x in range(n)]
    iv2=[(iv[x],tuple(sorted((iv[y],cod[x][y]) for y in range(n) if y!=x))) for x in range(n)]
    return iv2
def canon(G,n):
    iv=vinv(G,n)
    keys=sorted(set(iv))
    cells=[[x for x in range(n) if iv[x]==k] for k in keys]
    best=None;bp=None
    for choice in itertools.product(*[itertools.permutations(c) for c in cells]):
        order=[x for c in choice for x in c]
        p=[0]*n
        for i,x in enumerate(order): p[x]=i
        f=norm([(p[a],p[b],p[c]) for a,b,c in G])
        if best is None or f<best: best=f;bp=p
    return best,bp
