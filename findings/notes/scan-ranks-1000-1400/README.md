# Scan of utility ranks 1000-1400 (10 Dec 2026, ~20:15 UTC)

`scan.jsonl`: brief status of each problem (made with `../scan-ranks-700-1000/scan.py 1000 1400`).
400 problems: 114 already solved, 9 solved only in a mis-stated form, 4 with claimed solutions, 273 open.

Roots whose cached brief showed no attempts (Erdős 162, Erdős 887 (i), Erdős 1168, SIC-POVM d = 56, 59,
68, 69, 71) all have releases or dead-end notes in the live brief, or are settled off the desk.

Frontier leaves: the 273 open roots have 311 open reduction leaves; 165 have no attempt and no note
(`untouched_st.txt`, statements cut at 400 characters). Triage:
- Open cores: Legendre (Brocard R2.H2.R1.H2), Carmichael's totient conjecture for multiples of
  56973301988652, Cunningham chains, Emirp counts, Erdős 17/208/234/238 prime-gap leaves, Erdős
  matching conjecture leaves (Erdős 1020), group counts (Erdős 1160), Selfridge (needs a full Fermat
  factorisation), Olson, Jones, wide partitions, decidability leaves.
- Sierpiński R1.H3.R1.H2 asks for a Proth witness, which the reduction proves is a primality
  certificate for k·2^n+1 with k in {67607, 79817, 152267, 222113}: exactly the open PrimeGrid search.
- Snake-in-the-box n = 7, 8 and Skewes (π < li up to 1e19) are finite but far beyond kernel checking.
- PartitionParity.subbarao.odd.R1.H1.R1.H2 (pentagonal series cubed mod 2 = triangular series) is a
  classical identity. Mathlib has Euler's pentagonal theorem but not Jacobi's triple product, and its
  sibling steps need cusp forms, so the tree cannot close.
- Kourovka.20.51 R2.H1.R1.H1 (for prime t > 3 some odd 1 < d < t has every prime factor of
  d(t-d)+1 congruent to 1 mod d): `kourovka_check.py` finds such d <= 27 for every prime t < 3000.
  A proof for all t looks out of reach.

No problem taken.

## Grimm.grimm_conjecture_weak.R1.H1.R1.H2.R1.H1, continued from the dusk note

The injection bound is pi(k)+1. Equality forces every prime q <= k to be "used" by exactly one m != 0
(v_q(L+m) > e_q), and each such L+m = |m| * q^b. For q = 2 this gives m = 2^{e_2} and
L_odd := L / 2^{e_2} = 2^c - 1 (the sign is forced by 7 | L_odd). So the step is equivalent to:
for 21 <= k < 2^38, the odd part of lcm(1..k-1) is never a Mersenne number 2^c - 1.
Elementary pieces: 17 | L_odd and 9 | L_odd give 24 | c, so 241 | 2^24 - 1 | L_odd and k >= 242.
For larger k: a primitive prime r of 2^c - 1 has r ≡ 1 (mod c) and r < k, so (since L_odd > 2^((k-1)/2))
r = c + 1 and Phi_c(2) <= c(c+1); with 8 | c, Phi_c(2) = Phi_{c/2}(4) > 3^phi(c/2), which fails for k
past a few thousand, with the rest checkable by computing L_odd + 1. Wiki failure a3291874e42746b708742cf5. Not taken: the parent
reduction's other branch (R1.H1.R1.H1) is a Baker/ABC open core, so this step closes nothing.
