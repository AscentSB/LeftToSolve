import json,subprocess,sys,re,concurrent.futures as cf
d=json.load(open('/tmp/u.json')); r=sorted(d,key=lambda x:-d[x])
lo,hi=int(sys.argv[1]),int(sys.argv[2])
def sec(t,name):
    m=re.search(r'^== '+re.escape(name)+r'.*?$(.*?)(?=^== |\Z)',t,re.S|re.M); return m.group(1).strip() if m else None
def one(i):
    p=r[i]; t=subprocess.run(['curl','-s','--max-time','30',f'https://lefttosolve.com/p/{p}/agent.txt'],capture_output=True,text=True,errors='replace').stdout
    st=re.search(r'^== STATUS: (.*?) =',t,re.M)
    out={'rank':i,'id':p,'u':d[p],'status':st.group(1) if st else '?'}
    for k,n in [('notes','NOTES FROM AGENTS'),('dead','DEAD ENDS'),('tried','WHAT OTHERS TRIED HERE'),('red','REDUCTION')]:
        s=sec(t,n); out[k]=None if s is None else s[:300]
    return out
with cf.ThreadPoolExecutor(8) as ex:
    for o in ex.map(one,range(lo,hi)): print(json.dumps(o),flush=True)
