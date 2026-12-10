import json,itertools,sys
d=json.load(open('chain11c.json'))
L=d['levels']; classes={int(k):v for k,v in d['classes'].items()}
EX={3:1,4:3,5:7,6:14,7:23,8:36,9:53,10:75}
def mask(G):
    M=0
    for t in G:
        for p in itertools.permutations(t): M|=1<<(p[0]*121+p[1]*11+p[2])
    return M
def lst(x): return '['+', '.join(map(str,x))+']'
def hx(x): return '['+','.join(hex(v) for v in x)+']'
def clist(cl): return '['+', '.join(f'({i}, {j}, {k})' for i,j,k in cl)+']'
def cases(m,n,name):
    if n==1:
        return f'(by intro p hp; simp only [Ms{m}, List.mem_singleton] at hp; subst hp; exact {name}{m}_0)'
    s=f'(by\n      intro p hp\n      simp only [Ms{m}, List.mem_cons, List.not_mem_nil, or_false] at hp\n      rcases hp with {" | ".join(["rfl"]*n)}\n'
    s+=''.join(f'      · exact {name}{m}_{j}\n' for j in range(n))
    return s.rstrip('\n')+')'
R='set_option maxRecDepth 100000 in\nset_option maxHeartbeats 0 in\n'
out=['def Ms3 : List (ℕ × ℕ) := [(M3, 1)]\n']
for n in range(4,11):
    for j,G in enumerate(classes[n]):
        out.append(f'def M{n}_{j} : ℕ := {mask(G)}\n')
    out.append(f'def Ms{n} : List (ℕ × ℕ) := [{", ".join(f"(M{n}_{j}, {len(G)})" for j,G in enumerate(classes[n]))}]\n')
only=sys.argv[1] if len(sys.argv)>1 else None
for lv in L:
    m=lv['m'];E2=lv['E2']
    for j,c in enumerate(lv['cls']):
        Mn='M3' if m==3 else f'M{m}_{j}'
        cM=c['c']; B=E2-cM-1
        out.append(f'def C{m}_{j} : List (ℕ × ℕ × ℕ) := {clist(c["cl"])}\n')
        out.append(R+f'def Z{m}_{j} : List ℕ := {hx(c["cert"])}\n')
        tab=[f'({t}, {lst(s)}, {lst(r)}, M{m+1}_{jj}, {len(classes[m+1][jj])})' for t,s,r,jj in c['table']]
        out.append(R+f'def T{m}_{j} : List (ℕ × List ℕ × List ℕ × ℕ × ℕ) := [{", ".join(tab)}]\n')
        out.append(R+f'''theorem L{m}_{j} : LinkP {m} {E2} {Mn} {cM} Ms{m+1} :=
  link_step {m} (by norm_num) {B} {Mn} {cM} {E2} Ms{m+1} C{m}_{j} Z{m}_{j} T{m}_{j} (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
''')
    Pprev='base' if m==3 else f'P{m}_ok'
    out.append(f'''theorem P{m+1}_ok : P {m+1} {E2} Ms{m+1} :=
  step {m} {EX[m]} {E2} Ms{m} Ms{m+1} (by norm_num) (by intro g k h1 h2; omega)
    {cases(m,len(lv['cls']),'L')}
    {Pprev}
''')
for j,f in enumerate(d['fin']):
    out.append(f'def C10_{j} : List (ℕ × ℕ × ℕ) := {clist(f["cl"])}\n')
    out.append(R+f'def Z10_{j} : List ℕ := {hx(f["cert"])}\n')
    out.append(R+f'''theorem B10_{j} : BoundP 10 27 M10_{j} :=
  bound_step 10 (by norm_num) 27 M10_{j} C10_{j} Z10_{j} (by decide +kernel) (by decide +kernel)
''')
out.append('theorem bound10 : ∀ p ∈ Ms10, BoundP 10 27 p.1 := '+cases(10,len(d['fin']),'B')+'\n')
s='\n'.join(out)
open('Data11c.lean','w').write(s)
print(len(s.encode()))
