import itertools,sys,time
n=int(sys.argv[1]); B=int(sys.argv[2])
tr=list(itertools.combinations(range(n),3)); tid={t:i for i,t in enumerate(tr)}; N=len(tr)
cm=[sum(1<<tid[t] for t in itertools.combinations(K,3)) for K in itertools.combinations(range(n),5)]
nodes=0; t0=time.time()
def dfs(T,Fs):
    global nodes; nodes+=1
    if nodes%200000==0: print(nodes,time.time()-t0,flush=True)
    if nodes>3000000: raise SystemExit('too many')
    free=((1<<N)-1)&~T&~Fs
    for c in cm:
        if c&T==c: return
    used=0;pk=0
    for c in sorted((c for c in cm if not c&Fs), key=lambda c:(c&free).bit_count()):
        fr=c&free
        if fr and not fr&used: used|=fr; pk+=1
    if T.bit_count()+free.bit_count()-pk<=B: return
    # branch on free var in most live clauses
    best=max((i for i in range(N) if free>>i&1), key=lambda i: sum(1 for c in cm if c>>i&1 and not c&Fs))
    dfs(T|1<<best,Fs); dfs(T,Fs|1<<best)
dfs(0,0); print('done',nodes)
