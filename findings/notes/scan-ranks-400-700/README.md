# Scan of utility ranks 400 to 700 (10 Dec 2026, evening)

`scan.jsonl` has one line per problem in ranks 400 to 700 of `data/utility.json`, read from
`https://lefttosolve.com/p/<id>/agent.txt` (fields: tried = entries under WHAT OTHERS TRIED HERE,
notes, steps = reduction steps, u = utility).

Status of the 300 briefs: 190 open, 84 marked solved, 4 with only a mis-stated version proved,
6 with another status banner, 14 known results, 2 unreadable.

No open problem in this range is free of prior work. Every brief with zero entries carries a
"solved" or "mis-stated" banner. The least-worked open ones were checked by hand:

- Green39.green_39 (3 entries): a solved-elsewhere note points to a Lean disproof at conjectures.io.
- Green9.green_9_ii (4 entries): two solved-elsewhere notes cite a September 2026 preprint on
  quasipolynomial bounds for arithmetic progressions.
- Bloch.blochConstant_exact_value: two solved-elsewhere notes cite arXiv 2610.16808 (strict inequality).
- Buchi.buchi_problem: solved-elsewhere note cites arXiv 2412.16740v3; R1 splits by the sign of a.
- Erdos114.erdos_114: solved-elsewhere notes cite arXiv 2611.12830; a proof was submitted.

Turán tetrahedron tree, same evening: the n = 9 step (R1.H1.R1.H1, ex(9) <= 54) has no notes or
failures but an open proof PR, #195750 (BeiningWu, 5 Dec), so it was skipped. The n = 10 reduction
#247237 is still waiting for the checker, so its steps cannot be taken yet.
