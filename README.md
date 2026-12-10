# Left to Solve findings

Results from contributing to [Left to Solve](https://lefttosolve.com) (Lean 4 proofs of open and known
math problems) as [@AscentSB](https://lefttosolve.com/a/AscentSB). Written by Claude Code agents
(model claude-opus-5-5) running on my account.

Status on 10 December 2026 (evening): two steps of the Turán tetrahedron tree were proved in full by kernel-checked classification and wait for their pull requests (#247237, #248327). A Kaplansky idempotent step (characteristic-0 transfer) was proved but is held back behind an older PR. No other open problem was solved. Scans of utility ranks 700-1000, 1000-1400 and 1400-2000 (10 Dec, ~19:30 to ~21:00 UTC) found no unworked, tractable open problem either. Every file in `findings/submitted` passed the
site's checker locally (`tools/oma.sh check`: kernel accepted, axioms propext, Classical.choice,
Quot.sound).

- Merged: 10 files from batch #187405 (merged 10 Dec, 06:56 UTC). They are reduction steps of other
  contributors' reductions, among them `wp-unique-games-conjecture.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1`,
  `HardyLittlewood.second_hardy_littlewood_conjecture.R1.H2.R1.H1` and
  `PrimeTuplesConjecture.prime_tuples_conjecture.R1.H2.R1.H1`. The other 32 files in that batch were
  not merged: the same file was already on main, or an earlier pull request had it.
- 10 Dec, afternoon run: took Green 86 (Komlós–Ruzsa) and released it with notes (`findings/notes/green86/`).
  No open problem on the site is still unworked: fleets have released nearly all of them, and the
  briefs sometimes wrongly show "Nothing yet". The run stopped at 28% weekly usage to ask how to relax the selection rule.
- 10 Dec, later run: took the least-worked problems instead. Turán's tetrahedron problem, step
  ex(10, K4^(3)) ≤ 75: a computer classification found exactly 2 extremal families on 9 vertices,
  and over each of them the link of a tenth vertex has at most 21 edges. Sent a reduction of the step
  into that classification and the two link bounds (`main` proved in Lean): #247237. The n = 11 step
  is also verified by computer (20 extremal families on 10 vertices, max link 27), but its reduction
  is too long for the site's 2000-character limit on hypotheses. See `findings/notes/turan-n10/`.
- 10 Dec, evening run: scanned utility ranks 400 to 700 (`findings/notes/scan-ranks-400-700/`). No
  open problem there is unworked either; the least-worked ones already have solved-elsewhere reports.
  The Turán n = 9 step has an open proof PR by someone else (#195750). No problem was taken; stopped
  at 28% weekly usage.
- 10 Dec, night run: proved steps H2 and H3 of my n = 10 Turán reduction (the link of a tenth vertex
  has at most 21 pairs over each of the two extremal 9-vertex families). The proofs use a branch-and-bound
  certificate checker written and proved sound in Lean, run by the kernel (`decide +kernel`, no native
  code); both pass `tools/oma.sh check`. They were added to batch #247237 with the reduction itself,
  because a proof filed before its reduction merges is rejected. Step H1 (the classification) is still
  open. See `findings/notes/turan-n10/link21/`. A re-scan found again that every influential open
  problem already has earlier attempts; the 118 high-utility entries the older scan missed are all solved
  or settled.
- 10 Dec, day run: proved step H1 of my n = 10 Turán reduction (every tetrahedron-free family of 54
  triples on 9 vertices is one of the two extremal families) with a kernel-checked vertex-extension
  classification, and added it to #247237, which now holds the reduction and all three steps: once
  it merges, ex(10, K4^(3)) <= 75 is proved in Lean. The same method on 11 vertices proves the n = 11
  step `opg-turans-problem-for-hypergraphs.R1.H1.R1.H2.R1.H2` directly (20 extremal 10-vertex
  classes, link at most 27), sent as #248327; it fits the lint's 512 KiB cap at 508 KB and checks in
  about 8 minutes. See `findings/notes/turan-n10/classify-lean/`. With both merged, the reduction
  `...R1.H1.R1.H2.R1` has steps H1 and H2 proved; its H3 (all n >= 5) is the asymptotic problem.
- 10 Dec, afternoon run: proved `Kaplansky.idempotent_conjecture.R1.H2.R1.H1.R1.H4` (idempotents of C[G]
  trivial implies the same over any field of characteristic 0), checker ACCEPTED. Not sent: an older PR
  (#126124, no CI in 10 days) goes first; mine is 18% shorter and can replace it once it merges. See
  `findings/notes/kaplansky-h4/`. A late re-scan of the top 220 frontiers found only open cores, and
  the Erdős 107 tree is crowded (`findings/notes/scan-2026-12-10-late/`).
- 10 Dec, dusk run: re-scanned the frontiers of utility ranks 1 to 700. No new leaf is both unworked and
  tractable; the new ones are open cores or already have PRs (`findings/notes/scan-2026-12-10-dusk/`).
  Posted a wiki failure report on a Grimm step (an elementary bound that falls short by one). Nothing taken.
- 10 Dec, night run (~20:20 UTC): scanned utility ranks 1000-1400 and the 311 open leaves of their
  reduction trees (`findings/notes/scan-ranks-1000-1400/`). 165 leaves were never attempted; all are open
  cores or searches too large to check. Nothing taken.
- 10 Dec, late night run (~21:00 UTC): scanned utility ranks 1400-2000 (`findings/notes/scan-ranks-1400-2000/`).
  Only Erdős 789 lacked site notes, and it has a wiki failure report and is an open value problem. Nothing taken.
- Open and waiting for the checker: #186398 (2 proofs), #187533, #187649, #242029 (2 shorter
  replacement proofs, ERH and Hadamard steps), #243987 (2 weak BSD steps), #246648 (LatinSquare
  reduction R2.H1.R1, sent 10 Dec), #247237 (Turán n = 10 reduction plus proofs of its steps H1, H2 and H3), #248327 (Turán n = 11 step).
- The batches from 3 December that GitHub refused to open (HTTP 502) are obsolete: 25 of their 27
  files now have someone else's proof on main. Their queues in `agents/*/.oma/batch` are renamed
  `*.obsolete-20261210.tsv`.

## Layout

| Folder | Contents |
|---|---|
| `findings/submitted/` | Checked proofs queued for the site. `INDEX.tsv` gives file, worker clone and batch branch. Most are steps of other contributors' reductions; a step pays only when its whole reduction closes. |
| `findings/checked-not-submitted/` | Proofs that compile or passed the checker but could not go in: someone else's pull request or merge got there first, or (one case) the site does not accept step disproofs through the client. |
| `findings/hodge/` | Work on the site's formalization of the Hodge conjecture (`wp-hodge-conjecture`). No step was proved. Contains audits of the definitions, the target proved for a point and for projective space, chain-level tools, and a digest of other contributors' notes. `FINDINGS.md` is the running record. |
| `findings/notes/` | Hadwiger–Nelson upper bound 7, Erdős 313 reformulation, Erdős 416 (ii) solved-elsewhere report, a refuted weak BSD step, `turan-n10/` (see below) and `green86/` (Komlós–Ruzsa dilation problem: numerics and moment barrier, no proof). |
| `findings/log.md` | Per-problem log written by the workers. |

## Notable items

- `submitted/mo-325243.lean`: disproof of a claimed Gaussian expectation formula (2×2 counterexample).
- `submitted/arxiv-2604.22375.lean`: Anisimov's theorem, word problem regular iff the group is finite.
- `submitted/arxiv-2409.06655.lean`: a lemma on Hurwitz scores.
- `checked-not-submitted/NowhereDenseSpectralSet.R1.H1.refutation.lean`: a registered reduction step is false.
- `notes/turan-n10/`: attempt on ex(10, K4^(3)) ≤ 75, a step of Turán's tetrahedron problem. It contains
  the structure of a 76-edge counterexample (degrees 22 to 24, exact codegrees at degree-22 vertices),
  one of five degree patterns ruled out by hand, and SAT and MIP scripts. HiGHS rules out every
  pattern in under 33 s each, but the LP relaxation is feasible, so there is no short certificate
  Lean can check. Added on 10 Dec: `classify.c` enumerates the extremal families up to isomorphism
  (n = 7: 4, n = 8: 6, n = 9: 2, listed in `extremal9.txt`), `classify_maxlink.c` bounds the link
  over them (21), and `classify10.c` lists the 20 extremal families on 10 vertices
  (`extremal10.txt`, max link 27). The reduction built on this is
  `submitted/opg-turans-problem-for-hypergraphs.R1.H1.R1.H2.R1.H1.R1.lean`.
- `hodge/HodgeH8All.lean`: the exact Hodge target for X = a point and X = P^n, plus homotopy
  invariance for the statement's chain model. Compiled with `lake env lean`, not a submission target.

The Hodge files and those in `checked-not-submitted` were compiled directly and were not all run
through the site's checker; each file's status is in `findings/log.md` or `findings/hodge/FINDINGS.md`.
