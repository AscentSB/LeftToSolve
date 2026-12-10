# Kaplansky idempotent conjecture, step R1.H2.R1.H1.R1.H4 (characteristic-0 transfer)

Statement: if every idempotent of C[G] is 0 or 1, then the same holds in K[G] for every field K of
characteristic 0.

Proof (`../../checked-not-submitted/Kaplansky.idempotent_conjecture.R1.H2.R1.H1.R1.H4.lean`, passed
`tools/oma.sh check` on 10 Dec 2026, axioms propext, Classical.choice, Quot.sound):
1. The coefficients of an idempotent `a` generate a countable subfield `L` of `K`
   (`Subfield.cardinalMk_closure_le_max`).
2. `L` embeds into C: `Ω = AlgebraicClosure (FractionRing (MvPolynomial ℂ L))` has the cardinality of C,
   so `IsAlgClosed.ringEquiv_of_equiv_of_charZero` gives `Ω ≃+* ℂ`.
3. Lift `a` to `L[G]` (`MonoidAlgebra.range_map`), push it to `C[G]`, apply the hypothesis, and pull
   back along the injective maps (`MonoidAlgebra.map_injective`).

Not sent: an older PR by another account, #126124 (opened 30 Nov, a port of openai/math
`CoefficientDescent.lean`), had no CI run in 10 days, and `tools/oma.sh submit` refuses to send a
second proof while it waits. Mine is 2526 characters against its 3068 (tools/prooflen.py), so it
qualifies as a shorter replacement once #126124 merges. If #126124 is rejected instead, send it as is.

The rest of this reduction is a port of openai/math `lean/OAI/RingTheory/BassTrace` (74 files, about
1 MB of Lean on Lean v4.34.1). Step H1 (sparse-chain vanishing) needs about 900 KB of that chain,
well over the site's 512 KiB per-file limit, so porting it would take further reductions. It has no PR
and no attempts. H2 has an open PR (#128617), also from the reduction's author.
