import itertools,sys
G0=[tuple(map(int,s)) for s in "013 014 015 023 024 025 036 037 038 046 047 048 056 057 058 067 068 078 123 124 125 136 137 138 146 147 148 156 157 158 167 168 178 236 237 238 246 247 248 256 257 258 267 268 278 346 347 348 356 357 358 456 457 458".split()]
G1=[tuple(map(int,s)) for s in "013 014 015 023 024 025 026 037 038 046 047 048 056 057 058 067 068 078 123 124 125 126 137 138 146 147 148 156 157 158 167 168 178 234 235 236 247 248 257 258 267 268 278 346 347 348 356 357 358 367 368 456 457 458".split()]
pairs=list(itertools.combinations(range(9),2)); pid={p:i for i,p in enumerate(pairs)}
B=21
def run(G):
    cls=[(1<<pid[(a,b)])|(1<<pid[(a,c)])|(1<<pid[(b,c)]) for a,b,c in G]
    nodes=[0]
    def bound(T,Fs):
        free=((1<<36)-1)&~T&~Fs
        # unit propagation
        changed=True
        while changed:
            changed=False
            for c in cls:
                if c&Fs: continue
                t=c&T; fr=c&free
                if fr==0: return None,None,None   # violated
                if bin(fr).count('1')==1 and t.bit_count()==2:
                    Fs|=fr; free&=~fr; changed=True
        # greedy packing of clauses on free literals
        used=0; pk=0
        cand=[c for c in cls if not c&Fs]
        cand.sort(key=lambda c:(c&free).bit_count())
        for c in cand:
            fr=c&free
            if fr&used==0: used|=fr; pk+=1
        return T,Fs,T.bit_count()+free.bit_count()-pk
    def dfs(T,Fs):
        nodes[0]+=1
        T,Fs,b=bound(T,Fs)
        if T is None or b<=B: return
        free=((1<<36)-1)&~T&~Fs
        # branch var: free var in most live clauses
        best=None;bc=-1
        for i in range(36):
            if free>>i&1:
                cnt=sum(1 for c in cls if c>>i&1 and not c&Fs)
                if cnt>bc: bc=cnt;best=i
        dfs(T|1<<best,Fs); dfs(T,Fs|1<<best)
    dfs(0,0); return nodes[0]
print('G0',run(G0)); print('G1',run(G1))
