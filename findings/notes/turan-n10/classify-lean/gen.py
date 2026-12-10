import itertools,sys,json
EX={3:1,4:3,5:7,6:14,7:23,8:36,9:54}
G0=[tuple(map(int,s)) for s in "013 014 015 023 024 025 036 037 038 046 047 048 056 057 058 067 068 078 123 124 125 136 137 138 146 147 148 156 157 158 167 168 178 236 237 238 246 247 248 256 257 258 267 268 278 346 347 348 356 357 358 456 457 458".split()]
G1=[tuple(map(int,s)) for s in "013 014 015 023 024 025 026 037 038 046 047 048 056 057 058 067 068 078 123 124 125 126 137 138 146 147 148 156 157 158 167 168 178 234 235 236 247 248 257 258 267 268 278 346 347 348 356 357 358 367 368 456 457 458".split()]
PL=[(a,b) for b in range(9) for a in range(b)]   # colex
def pidx(x,y):
    a,b=min(x,y),max(x,y); return b*(b-1)//2+a
assert all(PL[pidx(a,b)]==(a,b) for a,b in PL)
def mask(G):
    M=0
    for t in G:
        for p in itertools.permutations(t): M|=1<<(p[0]*100+p[1]*10+p[2])
    return M
def norm(G): return tuple(sorted(tuple(sorted(t)) for t in G))
def apply(p,G): return norm([(p[a],p[b],p[c]) for a,b,c in G])
def find_iso(G,R,n):
    R=norm(R); Gs=norm(G)
    for p in itertools.permutations(range(n)):
        if apply(p,Gs)==R: return list(p)+list(range(n,10))
    return None
def canon(G,n):
    return min(apply(p,G) for p in itertools.permutations(range(n)))
def search(C,m,d):
    N=m*(m-1)//2
    cl=[(pidx(a,b),pidx(a,c),pidx(b,c)) for a,b,c in C]
    cm=[(1<<i)|(1<<j)|(1<<k) for i,j,k in cl]
    full=(1<<N)-1; sols=[]; nodes=[0]
    def dfs(T,Fs):
        nodes[0]+=1
        free=full&~T&~Fs
        for n_,c in enumerate(cm):
            if c&T==c: return ('bad',cl[n_])
        for n_,c in enumerate(cm):
            if c&Fs: continue
            fr=c&free
            if fr.bit_count()==1 and (c&T).bit_count()==2:
                v=fr.bit_length()-1
                return ('br',v,('bad',cl[n_]),dfs(T,Fs|fr))
        used=0;pk=[]
        for n_ in sorted(range(len(cm)),key=lambda n_:(cm[n_]&free).bit_count()):
            c=cm[n_]
            if c&Fs: continue
            fr=c&free
            if fr and fr&used==0: used|=fr;pk.append(cl[n_])
        b=T.bit_count()+free.bit_count()-len(pk)
        if b<=d-1: return ('bnd',pk)
        if b==d and T.bit_count()==d:
            sols.append(T); return ('sol',pk)
        assert free
        best=None;bc=-1
        for i in range(N):
            if free>>i&1:
                cnt=sum(1 for c in cm if c>>i&1 and not c&Fs)
                if cnt>bc: bc=cnt;best=i
        return ('br',best,dfs(T|1<<best,Fs),dfs(T,Fs|1<<best))
    tree=dfs(0,0)
    return cl,tree,sols,nodes[0]
def lean(t):
    if t[0]=='bad': return '(.bad %d %d %d)'%t[1]
    if t[0] in('bnd','sol'): return '(.%s [%s])'%(t[0],', '.join('(%d, %d, %d)'%x for x in t[1]))
    return '(.br %d %s %s)'%(t[1],lean(t[2]),lean(t[3]))
classes={3:[[(0,1,2)]]}
levels=[]
for m in range(3,9):
    n=m+1; d=EX[n]-EX[m]
    reps=[G0,G1] if n==9 else []
    repcanon={} 
    if n==9:
        for R in reps: repcanon[canon(R,9)]=R  # slow-ish but fine? 9! perms *2
    lv={'m':m,'d':d,'E':EX[m],'E2':EX[n],'cls':[]}
    for C in classes[m]:
        cl,tree,sols,nodes=search(C,m,d)
        table=[]
        for T in sols:
            G=list(C)+[(a,b,m) for i,(a,b) in enumerate(PL[:m*(m-1)//2]) if T>>i&1]
            cf=canon(G,n)
            if cf not in repcanon:
                assert n<9; repcanon[cf]=norm(G); reps.append(norm(G))
            R=repcanon[cf]
            sig=find_iso(G,R,n)
            rho=[0]*10
            for x in range(10): rho[sig[x]]=x
            table.append((T,sig,rho,[norm(x) for x in reps].index(norm(R))))
        lv['cls'].append({'M':mask(C),'cl':cl,'cert':lean(tree),'table':table,'nodes':nodes})
        print(m,'nodes',nodes,'sols',len(sols),file=sys.stderr,flush=True)
    classes[n]=reps
    lv['Ms2']=[mask(R) for R in reps]
    lv['nM2']=len(reps)
    levels.append(lv)
json.dump(levels,open('levels.json','w'))
print('done',{k:len(v) for k,v in classes.items()},file=sys.stderr)
