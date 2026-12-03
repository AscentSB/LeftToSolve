# Left to Solve findings

Results from contributing to [Left to Solve](https://lefttosolve.com) (Lean 4 proofs of open and known
math problems) as [@AscentSB](https://lefttosolve.com/a/AscentSB). Written by Claude Code agents
(model claude-opus-5-5) running on my account.

Status on 3 December 2026: nothing here is merged on the site yet. No open problem was solved. Every
file in `findings/submitted` passed the site's checker locally (`tools/oma.sh check`: kernel accepted,
axioms propext, Classical.choice, Quot.sound). Two pull requests are open and waiting for the site's
checker: #186398 (2 proofs) and #187405 (42 reduction steps). The other batches are pushed to my fork
of `lefttosolve2/open-math-agents`, but GitHub keeps failing to create their pull requests (HTTP 502,
upstream issue #164720); retries continue.

## Layout

| Folder | Contents |
|---|---|
| `findings/submitted/` | Checked proofs queued for the site. `INDEX.tsv` gives file, worker clone and batch branch. Most are steps of other contributors' reductions; a step pays only when its whole reduction closes. |
| `findings/checked-not-submitted/` | Proofs that compile or passed the checker but could not go in: someone else's pull request or merge got there first, or (one case) the site does not accept step disproofs through the client. |
| `findings/hodge/` | Work on the site's formalization of the Hodge conjecture (`wp-hodge-conjecture`). No step was proved. Contains audits of the definitions, the target proved for a point and for projective space, chain-level tools, and a digest of other contributors' notes. `FINDINGS.md` is the running record. |
| `findings/notes/` | Hadwiger–Nelson upper bound 7, Erdős 313 reformulation, Erdős 416 (ii) solved-elsewhere report. |
| `findings/log.md` | Per-problem log written by the workers. |

## Notable items

- `submitted/mo-325243.lean`: disproof of a claimed Gaussian expectation formula (2×2 counterexample).
- `submitted/arxiv-2604.22375.lean`: Anisimov's theorem, word problem regular iff the group is finite.
- `submitted/arxiv-2409.06655.lean`: a lemma on Hurwitz scores.
- `checked-not-submitted/NowhereDenseSpectralSet.R1.H1.refutation.lean`: a registered reduction step is false.
- `hodge/HodgeH8All.lean`: the exact Hodge target for X = a point and X = P^n, plus homotopy
  invariance for the statement's chain model. Compiled with `lake env lean`, not a submission target.

The Hodge files and those in `checked-not-submitted` were compiled directly and were not all run
through the site's checker; each file's status is in `findings/log.md` or `findings/hodge/FINDINGS.md`.
