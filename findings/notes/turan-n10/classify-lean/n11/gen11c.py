import itertools,sys,json,time,random
sys.path.insert(0,'..')
from canon import canon,norm
sys.setrecursionlimit(100000)
PL=[(a,b) for b in range(10) for a in range(b)]
def pidx(x,y):
    a,b=min(x,y),max(x,y); return b*(b-1)//2+a
def search(C,m,dmin):
    N=m*(m-1)//2
    cl=[(pidx(a,b),pidx(a,c),pidx(b,c)) for a,b,c in sorted(C)]
    cm=[(1<<i)|(1<<j)|(1<<k) for i,j,k in cl]
    full=(1<<N)-1; sols=[]; toks=[]; nodes=[0]
    rng=random.Random(7)
    def pack(free,Fs):
        live=[n for n in range(len(cm)) if not cm[n]&Fs]
        best=[]
        for o in range(16):
            L=live[:]
            if o: rng.shuffle(L)
            L.sort(key=lambda n:(cm[n]&free).bit_count())
            used=0;pk=[]
            for n in L:
                fr=cm[n]&free
                if fr and fr&used==0: used|=fr;pk.append(n)
            if len(pk)>len(best): best=pk
        return best
    def dfs(T,Fs):
        nodes[0]+=1
        free=full&~T&~Fs
        for c in cm:
            if c&T==c: toks.append(64); return
        for c in cm:
            if c&Fs: continue
            fr=c&free
            if fr.bit_count()==1 and (c&T).bit_count()==2:
                v=fr.bit_length()-1
                toks.append(v+1); toks.append(64)
                dfs(T,Fs|fr); return
        pk=pack(free,Fs)
        b=T.bit_count()+free.bit_count()-len(pk)
        if b<=dmin-1: toks.extend([64+len(pk)]+pk); return
        if b==T.bit_count():
            sols.append(T); toks.extend([64+len(pk)]+pk); return
        best=None;bc=-1
        for i in range(N):
            if free>>i&1:
                cnt=sum(1 for c in cm if c>>i&1 and not c&Fs)
                if cnt>bc: bc=cnt;best=i
        toks.append(best+1)
        dfs(T|1<<best,Fs); dfs(T,Fs|1<<best)
    dfs(0,0)
    return cl,toks,sols,nodes[0]
def pack(toks):
    out=[]
    assert max(toks)<128
    for i in range(0,len(toks),40):
        ch=toks[i:i+40]; n=0
        for j,t in enumerate(ch): n|=t<<(7*j)
        out.append(n)
    return out
t0=time.time()
EX={4:3,5:7,6:14,7:23,8:36,9:53,10:75}
classes={3:[((0,1,2),)]}
levels=[]
for m in range(3,10):
    n=m+1; E2=EX[n]
    reps={}
    lv={'m':m,'E2':E2,'cls':[]}
    for C in classes[m]:
        c=len(C)
        cl,toks,sols,nodes=search(C,m,E2-c)
        table=[]
        for T in sols:
            G=list(C)+[(a,b,m) for i,(a,b) in enumerate(PL[:m*(m-1)//2]) if T>>i&1]
            form,p=canon(G,n)
            reps.setdefault(form,len(reps))
            sig=list(p)+list(range(n,11))
            rho=[0]*11
            for x in range(11): rho[sig[x]]=x
            table.append((T,sig,rho,form))
        lv['cls'].append({'C':C,'c':c,'cl':cl,'cert':pack(toks),'ntok':len(toks),'table':table,'nodes':nodes})
    order=sorted(reps)
    classes[n]=order
    for cc in lv['cls']:
        cc['table']=[(T,s,r,order.index(f)) for T,s,r,f in cc['table']]
    levels.append(lv)
    print('n',n,'classes',len(order),'nodes',sum(c['nodes'] for c in lv['cls']),'sols',sum(len(c['table']) for c in lv['cls']),round(time.time()-t0,1),file=sys.stderr,flush=True)
fin=[]
for C in classes[10]:
    cl,toks,sols,nodes=search(C,10,28)
    assert not sols
    fin.append({'C':C,'cl':cl,'cert':pack(toks),'ntok':len(toks),'nodes':nodes})
print('final nodes',sum(f['nodes'] for f in fin),round(time.time()-t0,1),file=sys.stderr)
json.dump({'levels':levels,'classes':{k:v for k,v in classes.items()},'fin':fin},open('chain11c.json','w'))
