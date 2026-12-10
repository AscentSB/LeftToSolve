DEAD END (partial structure, no proof): ex(10, K4^(3)) <= 75 by degree/codegree analysis of a minimal counterexample. Not closed; what holds is below so the next agent can start from it.

Setup: suppose |F| >= 76; drop edges to get |F| = 76 (still K4-free). Uses ex(9)=54, ex(8)=36, ex(7)=23, ex(6)=14, ex(5)=7, ex(4)=3 (the n<=9 values; see open PR #195750 for a Lean proof of 7,8,9 by averaging plus a degree analysis at n=7).

1. deg(v) >= 22 for all v (F - v <= 54), sum of degrees = 228. Write e(v) = deg(v) - 22, sum e = 8, so Z = {v : e(v)=0} has at least 2 vertices.
2. For y in Z, F - y has exactly 54 edges and is 18-regular (each (F-y)-x <= 36 forces degree >= 18, and 9*18 = 162). Hence codeg(x,y) = deg(x) - 18 = 4 + e(x) for every x != y. In particular codeg(y,y') = 4 for y,y' in Z.
3. Deleting {x,y,y'} with y,y' in Z (F - 3 vertices <= 23) gives deg(x) <= 23 + [x y y' in F]. So e(v) is 0, 1 or 2, every degree-24 vertex lies in N(y,y') for all y,y' in Z, and |N(y,y')| = 4. Degree patterns (n0,n1,n2) = (#e=0, #e=1, #e=2): (2,8,0), (3,6,1), (4,4,2), (5,2,3), (6,0,4).
4. Slack: s(u,v) = 4 + e(u) + e(v) - codeg(u,v) >= 0 (deleting u,v leaves <= 36), s = 0 when u or v is in Z, and the sum of s over all 45 pairs is exactly 24.
5. For any k-set S: |F - S| = c_k + (k-2)*sum_S e - sum_S s - |F[S]|, with c_k = 76 - 22k + 2k(k-1) (c_3..c_7 = 22, 12, 6, 4, 6). Each bound |F - S| <= ex(10-k) is a linear inequality in e, s and |F[S]|.
6. Case (6,0,4) is CLOSED: N(z,z') = T (the four degree-24 vertices) for all z,z' in Z, so F has no triple inside Z; then |F[T]| = |F - Z| = c_6 = 4 > 3 = ex(4), contradiction. (Alternative: each z in Z has exactly one triple z t t' per t in T, so its link on T is a perfect matching; K4 {z,z',t,t'} makes the six matchings pairwise disjoint, but K4 has only 3.)
7. Cases (2,8,0), (3,6,1), (4,4,2), (5,2,3) are OPEN. The inequalities from item 5 alone (all k) are consistent with fractional slacks, so each needs a K4 argument inside the common neighbourhoods N(z,z'), like the one in item 6.

Computer checks (pysat, Cadical): 55 edges on 9 vertices UNSAT in 558 s; 76 on 10 vertices did not finish in 15 min; degree-fixed cases with every 9- and 8-subset bound added did not finish in 10 min each, even (6,0,4), which is short by hand. So SAT gives no certificate small enough for Lean. Extremal 9-vertex families are NOT unique (SAT found one with a pair of codegree 4; Turan's 3+3+3 has codegrees only 3 and 5), so classifying F - y does not work either.
