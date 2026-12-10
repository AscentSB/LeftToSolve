import itertools,sys
G0=[tuple(map(int,s)) for s in "013 014 015 023 024 025 036 037 038 046 047 048 056 057 058 067 068 078 123 124 125 136 137 138 146 147 148 156 157 158 167 168 178 236 237 238 246 247 248 256 257 258 267 268 278 346 347 348 356 357 358 456 457 458".split()]
G1=[tuple(map(int,s)) for s in "013 014 015 023 024 025 026 037 038 046 047 048 056 057 058 067 068 078 123 124 125 126 137 138 146 147 148 156 157 158 167 168 178 234 235 236 247 248 257 258 267 268 278 346 347 348 356 357 358 367 368 456 457 458".split()]
pairs=list(itertools.combinations(range(9),2)); pid={p:i for i,p in enumerate(pairs)}
B=21
def bits(m): return [i for i in range(36) if m>>i&1]
def run(G):
    cl=[(pid[(a,b)],pid[(a,c)],pid[(b,c)]) for a,b,c in G]
    cm=[(1<<i)|(1<<j)|(1<<k) for i,j,k in cl]
    stats={'nodes':0}
    def solve(T,Fs):
        stats['nodes']+=1
        free=((1<<36)-1)&~T&~Fs
        for n,c in enumerate(cm):
            if c&T==c: return ('bad',cl[n])
        for n,c in enumerate(cm):
            if c&Fs: continue
            fr=c&free
            if fr.bit_count()==1 and (c&T).bit_count()==2:
                v=fr.bit_length()-1
                return ('br',v,('bad',cl[n]),solve(T,Fs|fr))
        used=0; pk=[]
        order=sorted(range(len(cm)),key=lambda n:(cm[n]&free).bit_count())
        for n in order:
            c=cm[n]
            if c&Fs: continue
            fr=c&free
            if fr and fr&used==0: used|=fr; pk.append(cl[n])
        if T.bit_count()+free.bit_count()-len(pk)<=B: return ('bnd',pk)
        best=None;bc=-1
        for i in range(36):
            if free>>i&1:
                cnt=sum(1 for c in cm if c>>i&1 and not c&Fs)
                if cnt>bc: bc=cnt;best=i
        return ('br',best,solve(T|1<<best,Fs),solve(T,Fs|1<<best))
    return cl,solve(0,0),stats
def lean(t):
    if t[0]=='bad': return '(.bad %d %d %d)'%t[1]
    if t[0]=='bnd': return '(.bnd [%s])'%', '.join('(%d, %d, %d)'%x for x in t[1])
    return '(.br %d %s %s)'%(t[1],lean(t[2]),lean(t[3]))
if __name__=='__main__':
    which=sys.argv[1]; G={'G0':G0,'G1':G1}[which]
    cl,tree,st=run(G)
    print(st, file=sys.stderr)
    open(which+'_clauses.lean','w').write('['+', '.join('(%d, %d, %d)'%x for x in cl)+']')
    open(which+'_cert.lean','w').write(lean(tree))
