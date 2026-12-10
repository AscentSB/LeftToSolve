import re
RID='opg-turans-problem-for-hypergraphs.R1.H1.R1.H2.R1.H1.R1'
NS='OMA.R_opg_turans_problem_for_hypergraphs_R1_H1_R1_H2_R1_H1_R1'
for g,h,desc in [('G0','H2',"Turán's 3+3+3 construction `G0`"),('G1','H3','the second extremal family `G1`')]:
    full=open(f'Full_{g}.lean').read()
    body=full[full.index('namespace LinkCert\n')+len('namespace LinkCert\n'):full.index('end LinkCert')]
    doc=f'''/-!
Link bound over {desc} on `0, ..., 8` (step `{RID}.{h}`).

If `F` is tetrahedron-free and its triples avoiding `9` are exactly the 54 given ones, the link of
`9` is a set `L` of pairs of `0, ..., 8` such that no listed triple has all three of its pairs in
`L` (otherwise the triple and its three link triples form a tetrahedron). So `|L| ≤ 21` is a
finite problem on 36 Boolean variables with 54 clauses.

The proof is by reflection. `check` reads a branch-and-bound certificate whose leaves are either a
violated clause or a counting bound: the fixed-true pairs plus the free pairs, minus a packing of
clauses that are disjoint on their free pairs (each such clause loses at least one free pair).
`check_sound` proves that an accepted certificate bounds every assignment satisfying the clauses,
and the kernel runs `check` on the certificate (`decide +kernel`, no native code). The certificate
came from a short branch-and-bound search.
-/'''
    out=(f'import OMAReductions.R_opg_turans_problem_for_hypergraphs_R1_H1_R1_H2_R1_H1_R1\nimport Mathlib\n'
         f'-- Problem: step {RID}.{h}\n-- Credit: @AscentSB\n\n{doc}\n\nnamespace OMA.LinkCert{h}\n\n{body}\nend OMA.LinkCert{h}\n\n'
         f'theorem OMA.solution : type_of% @{NS}.{h} := by\n  intro F hF hfree hG\n  exact OMA.LinkCert{h}.link_bound F hF hfree hG\n')
    open(f'/home/ascent/LeftToSolve/open-math-agents/proofs/{RID}.{h}.lean','w').write(out)
    print(h,len(out))
