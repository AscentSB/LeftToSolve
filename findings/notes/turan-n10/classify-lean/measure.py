import itertools,sys
EX={4:3,5:7,6:14,7:23,8:36,9:54}
def canon(G,n):
    best=None
    for p in itertools.permutations(range(n)):
        s=tuple(sorted(tuple(sorted((p[a],p[b],p[c]))) for a,b,c in G))
        if best is None or s<best: best=s
    return best
def k4free(G,n):
    S=set(G)
    for K in itertools.combinations(range(n),4):
        if all(t in S for t in itertools.combinations(K,3)): return False
    return True
def search(C,m,d):
    # link on vertices 0..m-1 (new vertex m); clauses: triangle abc in C
    pairs=list(itertools.combinations(range(m),2)); pid={p:i for i,p in enumerate(pairs)}; N=len(pairs)
    cm=[(1<<pid[(a,b)])|(1<<pid[(a,c)])|(1<<pid[(b,c)]) for a,b,c in C]
    full=(1<<N)-1
    st={'nodes':0,'sols':[]}
    def dfs(T,Fs):
        st['nodes']+=1
        free=full&~T&~Fs
        for c in cm:
            if c&T==c: return
        for c in cm:
            if c&Fs: continue
            fr=c&free
            if fr.bit_count()==1 and (c&T).bit_count()==2:
                return dfs(T,Fs|fr)
        used=0;pk=0
        for c in sorted([c for c in cm if not c&Fs],key=lambda c:(c&free).bit_count()):
            fr=c&free
            if fr and fr&used==0: used|=fr;pk+=1
        b=T.bit_count()+free.bit_count()-pk
        if b<d: return
        if b==d and T.bit_count()==d:
            st['sols'].append(T); return
        if free==0:
            st['sols'].append(T); return
        best=None;bc=-1
        for i in range(N):
            if free>>i&1:
                cnt=sum(1 for c in cm if c>>i&1 and not c&Fs)
                if cnt>bc: bc=cnt;best=i
        dfs(T|1<<best,Fs); dfs(T,Fs|1<<best)
    dfs(0,full&0)
    return pairs,st
classes={4:[((0,1,2),(0,1,3),(0,2,3))]}
for n in range(5,10):
    d=EX[n]-EX[n-1]; seen={}
    for C in classes[n-1]:
        pairs,st=search(C,n-1,d)
        nsol=0
        for T in st['sols']:
            if T.bit_count()!=d: continue
            nsol+=1
            G=list(C)+[(a,b,n-1) for i,(a,b) in enumerate(pairs) if T>>i&1]
            assert k4free(G,n)
            if n<=8: seen.setdefault(canon(G,n),G)
            else: seen.setdefault(len(seen),G)
        print(n,'class nodes',st['nodes'],'sols',nsol,flush=True)
    classes[n]=list(seen.values()) if n<=8 else []
    print('n',n,'classes',len(classes[n]),flush=True)
