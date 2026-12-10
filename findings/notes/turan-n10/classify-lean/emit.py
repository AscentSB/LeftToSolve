import json,sys
L=json.load(open('levels.json'))
def lst(x): return '['+', '.join(map(str,x))+']'
out=[]
# class masks per level
masks={3:[None]}
for lv in L: masks[lv['m']]=[c['M'] for c in lv['cls']]
masks[9]=L[-1]['Ms2']
for m in range(4,10):
    for j,M in enumerate(masks[m]):
        out.append(f'def M{m}_{j} : ℕ := {M}\n')
for m in range(3,10):
    names='M3' if m==3 else ', '.join(f'M{m}_{j}' for j in range(len(masks[m])))
    out.append(f'def Ms{m} : List ℕ := [{names}]\n')
for lv in L:
    m=lv['m'];d=lv['d'];B=d-1
    for j,c in enumerate(lv['cls']):
        Mn='M3' if m==3 else f'M{m}_{j}'
        PL=[(a,b) for b in range(9) for a in range(b)]
        ctab=[]
        for (i,jj,k) in c['cl']:
            a,b=PL[i]; d2=PL[k][1]
            ctab.append(f'(({a}, {b}, {d2}), ({i}, {jj}, {k}))')
        out.append(f'def C{m}_{j} : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) := [{", ".join(ctab)}]\n')
        out.append(f'def Z{m}_{j} : Cert := {c["cert"]}\n')
        tab=[f'({t}, {lst(s)}, {lst(r)}, M{m+1}_{jj})' for t,s,r,jj in c['table']]
        out.append(f'def T{m}_{j} : List (ℕ × List ℕ × List ℕ × ℕ) := [{", ".join(tab)}]\n')
        out.append(f'''theorem L{m}_{j} : LinkP {m} ({B} + 1) {Mn} Ms{m+1} :=
  link_step {m} (by norm_num) {B} {Mn} Ms{m+1} C{m}_{j} Z{m}_{j} T{m}_{j} (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
''')
    E=lv['E']
    Pprev='base' if m==3 else f'P{m}_ok'
    n=len(lv['cls'])
    if n==1:
        hl=f'(by intro M hM; simp only [Ms{m}, List.mem_singleton] at hM; subst hM; exact L{m}_0)'
    else:
        hl=(f'(by intro M hM; simp only [Ms{m}, List.mem_cons, List.not_mem_nil, or_false] at hM\n'
            f'      rcases hM with {" | ".join(["rfl"]*n)}\n'+''.join(f'      · exact L{m}_{j}\n' for j in range(n)).rstrip('\n')+')')
    out.append(f'''theorem P{m+1}_ok : P {m+1} ({E} + {B} + 1) Ms{m+1} :=
  step {m} {E} ({B} + 1) Ms{m} Ms{m+1} (by norm_num) (by intro g k h1 h2; omega)
    {hl}
    {Pprev}
''')
open('Data.lean','w').write('\n'.join(out))
print(len('\n'.join(out)))
