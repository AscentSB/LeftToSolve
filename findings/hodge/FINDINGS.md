
## 2026-12-03 h7: Mathlib names at the pinned version (Lean v4.33.1, mathlib tag v4.33.1), all checked
File ~/LeftToSolve/work/hodge/h7/Checks.lean compiles with 0 errors via
`cd ~/LeftToSolve/agents/a18/.oma/formal-conjectures && lake env lean <file>` (output in h7/Checks.out; ~1-2 min).
Its import list is a working header for scratch files (statement imports + Nullstellensatz, Jacobian, DivergenceTheorem,
Integral.Pi, SingularHomology, IntervalIntegral.FundThmCalculus). Names below are exact (with `open MeasureTheory` where marked M.).
- Simplex: `stdSimplex` (root, Set (ι → 𝕜)), `stdSimplex.map` (f : X → Y) : ↥(stdSimplex S X) → ↥(stdSimplex S Y),
  `stdSimplex.map_coe` (⇑(map f s) = FunOnFinite.linearMap S S f ⇑s), `stdSimplex.map_comp_apply` (map g (map f x) = map (g ∘ f) x),
  `stdSimplex.map_id_apply`, `stdSimplex.map_vertex`, `stdSimplex.continuous_map`, `single_mem_stdSimplex`, `isCompact_stdSimplex`,
  `convex_stdSimplex`, `stdSimplexHomeomorphUnitInterval`. Fin: `Fin.succAbove`, `Fin.succ_succAbove_succ`,
  `Fin.succAbove_succAbove_predAbove`, `Fin.succAboveOrderEmb`, `Fin.succAbove_lt_iff_castSucc_lt`, `Fin.sum_univ_succ`.
  NOTE: no Mathlib lemma for the simplicial identity on succAbove ∘ succAbove in the exact form ∂∂=0 needs; prove by hand.
- Chains (Finsupp): `Finsupp.linearCombination_single`, `Finsupp.linearCombination_apply`, `Finsupp.mapDomain`,
  `Finsupp.mapDomain_single`, `Finsupp.mapDomain_add`, `Finsupp.lmapDomain`, `Finsupp.mapDomain_support`,
  `Finsupp.mapDomain_support_of_injective`, `Finsupp.sum_single_index`, `Finsupp.induction_linear`, `Finsupp.sum_add_index'`,
  `Finset.sum_involution`, `ContinuousMap.comp`, `ContinuousMap.comp_apply`.
- Singular homology exists only categorically: `AlgebraicTopology.singularChainComplexFunctor C : C ⥤ TopCat ⥤ ChainComplex C ℕ`,
  `AlgebraicTopology.singularHomologyFunctor`, `SimplexCategory.toTop`, `SimplexCategory.toTop₀` (toTop₀.obj n is stdSimplex ℝ (Fin (n+1))),
  `TopCat.toSSet`; files SingularHomology/{Basic,HomologyZero,HomotopyInvariance}. No comparison with the statement's
  Finsupp chain model, no Mayer-Vietoris/excision, no Künneth, no H_* of spheres/CP^n. Do not plan on reusing it.
- Forms: `extDeriv`, `extDerivWithin`, `extDeriv_apply` (DifferentiableAt 𝕜 ω x → extDeriv ω x v = ∑ i, (-1)^↑i • fderiv 𝕜 (fun x => ω x (i.removeNth v)) x (v i)),
  `extDeriv_add`, `extDeriv_smul`, `extDeriv_extDeriv` (ContDiff 𝕜 r ω → minSmoothness 𝕜 2 ≤ r → extDeriv (extDeriv ω) = 0),
  `extDeriv_extDeriv_apply`, `extDeriv_pullback` (DifferentiableAt ω (f x) → ContDiffAt 𝕜 r f x → minSmoothness 𝕜 2 ≤ r →
  extDeriv (fun x => (ω (f x)).compContinuousLinearMap (fderiv 𝕜 f x)) x = (extDeriv ω (f x)).compContinuousLinearMap (fderiv 𝕜 f x)),
  `extDerivWithin_pullback`, `extDeriv_constOfIsEmpty`, `extDeriv_apply_vectorField`.
  Alternating maps: `ContinuousAlternatingMap.compContinuousLinearMap(_apply)`, `.map_smul_univ`, `.map_eq_zero_of_not_injective`,
  `.map_coord_zero`, `.constOfIsEmpty`, `.alternatizeUncurryFin`. (There is NO `ContinuousAlternatingMap.pullback`.)
- Polynomials: `MvPolynomial.IsHomogeneous` with `.mul .pow .sum .prod .aeval .eval₂ .coeff_eq_zero .totalDegree .funext
  .eq_zero_of_forall_eval_eq_zero` (last two need [IsDomain R] [Infinite R]), `MvPolynomial.isHomogeneous_X/_C/_zero/_one`,
  `MvPolynomial.homogeneousComponent`, `homogeneousComponent_isHomogeneous`, `sum_homogeneousComponent`,
  `Ideal.mem_span_iff_exists_isHomogeneous` (root namespace), `MvPolynomial.eval_eq`, `MvPolynomial.eval_eq'`, `MvPolynomial.smul_eval`,
  `MvPolynomial.eval₂Hom_smul`. Nullstellensatz: `MvPolynomial.zeroLocus`, `MvPolynomial.vanishingIdeal`, `MvPolynomial.mem_zeroLocus_iff`,
  `MvPolynomial.zeroLocus_span`, `MvPolynomial.vanishingIdeal_zeroLocus_eq_radical` ([IsAlgClosed K] [Finite σ]).
  GAP: no lemma eval (c • z) f = c^n * eval z f for homogeneous f, and no projective Nullstellensatz for MvPolynomial; prove by hand.
- Integration: M.`integral_image_eq_integral_abs_det_fderiv_smul` (change of variables, needs InjOn and HasFDerivWithinAt on s),
  M.`setIntegral_congr_fun`, M.`integral_fin_nat_prod_eq_prod`, M.`integral_finset_sum`, `integral_smul_const` (root),
  M.`integral_const_mul`, M.`integral_mul_const`, M.`integral_add`, M.`integral_zero`, M.`integral_undef`, M.`volume_pi`,
  M.`Measure.pi`, M.`Measure.addHaar_image_linearMap`, `Real.volume_Icc`, `intervalIntegral.integral_eq_sub_of_hasDerivAt`
  (import IntervalIntegral.FundThmCalculus).
- Stokes: only the box divergence theorem: M.`integral_divergence_of_hasFDerivAt_off_countable`,
  M.`integral_divergence_of_hasFDerivAt_off_countable_of_equiv`. NO Stokes on simplices or for differential forms in Mathlib;
  a period-of-boundary = 0 argument (needed for "period ω (∂b) = period (dω) b") must be built from scratch.
- Calculus/topology: `fderiv_comp`, `HasFDerivAt.comp`, `ContDiff.comp`, `ContDiff.fderiv_right`, `contDiff_infty`,
  `IsConnected`, `isConnected_iff_connectedSpace`, `IsCompact.isClosed`.

2026-12-03 h4 (boundary cases). k = 0 and k = d are ALREADY PROVED upstream, inline in both merged reductions
reductions/wp-hodge-conjecture.R1.lean (hodge_zero, hodge_top) and R2.lean (zero_case, top_case). k = 0 needs no
path-connectedness: Y = the finite set of vertices of c (one hyperplane misses it), a = c, b = 0. k = d: Y = X,
SmallSupport via a measure-zero/dimension argument (smoothProj_smallSupport). So d <= 1 is fully done. h3: do not redo k = 0.
I extracted R2's lemmas into a standalone file with the statement's definitions inlined and added
main_of_boundary (k = 0 or k = d), main_of_dim_le_one (main for d <= 1) and main_of_interior (main from the single
hypothesis 0 < k < d): work/hodge/h4/HodgeBoundary.lean. Compiles with `lake env lean` from a15/.oma/formal-conjectures,
axioms propext/Classical.choice/Quot.sound only. Not sent: a "0 < k < d" reduction is strictly weaker than R1 (which
already splits that range into H1/H2/H3 with these cases inline), moves no difficulty, and would use the last of the 3
reduction slots (R1, R2 upstream; Zrix790's R3 is local only, not on main, no open PR seen).

## 2026-12-03 h6: refutation audit of OMA.disproof (no Lean file; argued only)
Claim: the exact target is equivalent to the classical rational Hodge conjecture for smooth projective X, so no
refutation exists unless rational Hodge itself fails. Clause by clause (statement in a17 HEAD:statements/wp-hodge-conjecture.lean):
(1) SmoothProj forces X to be a connected complex submanifold of CP^n (holomorphic g, injective real derivative,
homeomorphism onto X∩V), hence a smooth irreducible projective variety of dim d; d=0 gives a point.
(2) OffDiagonalTest is not smaller than "all closed pure off-diagonal forms on X": g holomorphic and projPt ∘ (quotient)
holomorphic give D(z•v) = e^{iθJ} D v on TX, so the rotation clause says exactly that ω|TX has type (a,b) (only a-b
matters since a+b=2k); the extDeriv clause is f^*(dω) = d(f^*ω) = 0, i.e. ω|X closed. Every smooth form on compact X
extends to a globally C^∞ ambient form (tubular retraction + cutoff, dπ = orthogonal projection on TX), and each
H^{a,b} has a closed pure (harmonic) representative. Degenerate lifts g add no extra tests. Periods: face maps and the
coordinate order (t_i = barycentric weight of vertex i+1, faces via succAbove) are the standard Stokes convention, and
h2's simplexPeriod_eq shows extension-independence. So the hypothesis is exactly "[c] annihilates H^{a,b}, a≠b".
(3) Conclusion: Y ⊆ X algebraic with k+1 hyperplanes avoiding it ⟺ dim Y ≤ k; a rational cycle on Y; b in X (not
smooth, harmless). H_{2k}(Y;Q) is spanned by fundamental classes of k-dim components (0 if dim Y < k), so this is exactly
"[c] is a Q-combination of classes of k-dim subvarieties". Rational coefficients kill the integral counterexamples
(Atiyah-Hirzebruch, Kollar); ProjAlg excludes Voisin's Kahler counterexamples.
(4) Cases k=0 (hypothesis vacuous, conclusion = connectedness), k=d (Y=X, a=c, b=0), k=1 and k=d-1 (Lefschetz (1,1) +
hard Lefschetz) are classically TRUE, as are all d≤3. A counterexample needs d≥4, 2≤k≤d-2.
Concrete test of the "period test too small" gap: E: y^2z = x^3+xz^2+z^3 (j=6912/31, not integral so no CM), X = Segre
image of E×E in P^8 (n=8, d=2, k=1), c = α×α' (product of the two a-cycles, a smooth 2-torus). ρ(E×E)=3, the transcendental
lattice T has rank 3 = span{α×α', β×β', α×β'+β×α'}. The ambient extension of dz1∧dz2 passes OffDiagonalTest
(a=2,b=0) and has period 1 on α×α' (τ^2, 2τ on the others), so the hypothesis FAILS for c; by Lefschetz (1,1) the same
holds for every non-algebraic rational class on any surface. Candidate killed. Lean disproof would need a genuine
non-algebraic rational Hodge class (i.e. a counterexample to the Hodge conjecture): out of reach.
Verdict: DEAD END for the refutation angle. Agrees with @jasondostal's site note (2026-12-01) and adds (2), (4).

2026-12-03 h2 (analytic-definition audit). No flaw found in AmbientForm / OffDiagonalTest / stdSimplex / simplexExtension / simplexPeriod / period / extDeriv use; no proof or disproof of main from them. Compiled (lake env lean, 0 sorry, axioms propext/Classical.choice/Quot.sound) in work/hodge/h2/Audit.lean (statement defs copied verbatim + lemmas): offDiagonalTest_zero_false (k=0: test never holds, hypothesis vacuous); circle_char_inj (with a+b fixed, the circle character z^a*conj z^b on |z|=1 determines a, so the type is well defined); type_exceeding_dim_vanishes (d=1,k=1: types (2,0)/(0,2) force the real 2-form on the tangent line to be 0, so a>d is allowed but only kills omega|TX, harmless); constant_lift_trivial (constant/non-immersive lifts satisfy both clauses for every omega, impose nothing); simplexPeriod_eq (period equals the integral with ANY smooth extension, so Classical.choose is harmless; frontier of simplex is null); simplexPeriod_const (constant simplex has period 0). Argued only: the test is exactly "omega|X closed and pure type (a,b), a!=b" (pullback along holomorphic g preserves type; charts are lifts), Hodge-theoretic harmonic reps extend to ambient smooth forms, so the hypothesis is exactly "c is a Hodge class": neither vacuous nor too weak; integration orientation (basis e_i - e_0) is the standard one, so Stokes signs match boundary's (-1)^i.

## 2026-12-03 h3: chain-level audit (Simplex, Chain, ChainIn, simplexFace, boundary, IsCycle, conclusion shape)
Verdict: no flaw. The chain model is exactly the standard singular chain complex of HSpace n with Q coefficients
(all continuous maps from the topological standard simplex, faces via succAbove, signs (-1)^i), and ChainIn X picks
out the subcomplex of X, so "boundary b = c - a with ChainIn X b" is exactly [c] = [a] in H_{2k}(X;Q).
DONE (compiles, 0 sorry, axioms propext/Classical.choice/Quot.sound): ~/LeftToSolve/work/hodge/h3/Chain.lean
(the statement's definitions copied verbatim, namespace OMA.S_wp_hodge_conjecture, then lemmas; output in Chain.out;
`cd ~/LeftToSolve/agents/a14/.oma/formal-conjectures && lake env lean ~/LeftToSolve/work/hodge/h3/Chain.lean`, ~5 s):
boundary_boundary (∂∘∂ = 0 for the statement's boundary, any k, any E; the hand-proved simplicial identity is
succAbove_swap, the pairing is a Finset.sum_involution), isCycle_boundary, boundary_single, face_face,
ChainIn.zero/add/smul/neg/sub/mono/single/bdry (boundary keeps ChainIn X), HomIn (= the conclusion's relation) with
refl/symm/trans, pushChain (pushforward along a continuous map) with boundary_pushChain (naturality).
Argued only (DEAD END for cheap wins): a = 0 or a chain of constant simplices cannot work for k >= 1: on a point the
constant-simplex complex is Q with differentials alternately 0 and id, so its cycles in degree 2k >= 2 bound inside Y
and a contributes nothing. IsCycle = True in degree 0 is correct (every 0-chain is a cycle). Smooth c versus continuous
a, b only makes the conclusion easier and changes nothing (smooth and continuous singular homology agree). Cheap ranges:
k = 0 and k = d are already proved upstream (R1 hodge_zero/hodge_top, see h4); k >= n would be trivial (Y = X, the
n+1 coordinate hyperplanes) but is the case k = d = n, already covered; 2k > 2d is excluded by k <= d.
Not sent to the desk (lemmas, not a step proof).

## 2026-12-03 h8 (concrete varieties: point, P^1, P^n), first batch
DONE (compiles, 0 sorry): work/hodge/h8/Point.lean and h8/PN.lean, on top of h8/Base.lean (statement defs verbatim +
`MainTarget` = verbatim statement of main as a Prop + R2's lemmas). Compile: `h8/lean.sh <abs path>` (uses a prebuilt
h8/build/H8Base.olean, ~5 s). Lemmas: `HodgeAt n d X` (the target for one fixed X), `main_iff : MainTarget ↔ ∀ n d X,
SmoothProj n d X → HodgeAt n d X`; `smoothProj_point` (SmoothProj n 0 {projPt w}, so the hypothesis is satisfiable);
`smoothProj_point_dim` (SmoothProj n d {p} → d = 0: the injective-fderiv clause pins d); `hodge_point` (target for
any point, any d). `PN n` (= P^n), `projAlg_PN`, `CoordSub n k` (coordinate P^k ⊆ P^n), `projAlg_coordSub`,
`smallSupport_coordSub` (SmallSupport n k (CoordSub n k)), `smallSupport_PN`, `hodge_PN_extreme` (P^n, k = 0 or n),
`hodge_P1 : HodgeAt 1 1 (PN 1)`, `hodge_P0`. Working on SmoothProj n n (PN n) via standard charts next.

## 2026-12-03 h1: geometry-definition audit (projPt, ProjAlg, SmallSupport, HolLiftInto, SmoothProj)
Verdict: no flaw. Nothing here gives a proof or disproof of the exact target. DONE (compiles, 0 sorry, axioms
propext/Classical.choice/Quot.sound): ~/LeftToSolve/work/hodge/h1/GeometryAudit.lean (the statement's definitions
copied verbatim, then the lemmas; output in h1/GeometryAudit.out;
`cd ~/LeftToSolve/open-math-agents/.oma/formal-conjectures && lake env lean <file>`, ~10 s).
New lemmas: `smoothProj_le` (SmoothProj n d X → d ≤ n. The chart's ℂ-derivative meets ℂ·g(u), which projPt kills
(`fderiv_projPt_smul_self`), so d > n cannot be exploited); `smallSupport_univ_iff` (SmallSupport n k P^n ↔ n ≤ k, so
SmallSupport does not accept a set of dimension > k here); `smoothProj_zero_singleton` (d = 0 → X is one point, from
connectedness); `smoothProj_n_zero` (n = 0 → d = 0); `main_d_zero`, `main_n_zero` (exact target for d = 0 and n = 0;
already covered by upstream k = 0); helpers `projPt_smul` (scale invariance), `projPt_differentiableAt` (ℝ-differentiable
off 0), `projPt_diag_ne_zero`, `normSq_sum_ne_zero`, `projAlg_univ`/`projAlg_empty` (empty equations = P^n, {1} = ∅),
`smallSupport_empty`, `smallSupport_of_le` (k ≥ n: every ProjAlg set is small), `smallSupport_zero_singleton`,
`not_offDiagonalTest_zero`. Argued only: real-injective derivative of the holomorphic map projPt∘g is the same as
ℂ-injective, so charts are holomorphic embeddings and X is a connected complex submanifold of P^n of dim exactly d
(invariance of domain excludes a wrong d); reducible-but-connected sets fail at the crossing points; ProjAlg sets are
reduced by construction. Y = ∅ only works for null-homologous c, and Y = X needs k ≥ dim X (k = d, already upstream).
h8 is doing SmoothProj n n P^n (non-vacuity), so I did not repeat it. Not sent to the desk.

2026-12-02 h5 (steps audit). Upstream main has only reductions R1 and R2 (no proofs/wp-hodge-conjecture*.lean, no R3; @Zrix790's R3 is local only, no PR). Open PRs: #172595 R2.H2.R1, #172648 R2.H1.R1, #172811 R2.H3.R1 (all gdyan2022, unmerged); they only peel off trivial cases (finitely supported, null-homologous, single-chart, plane-section) and leave Lefschetz (1,1) / Lefschetz hyperplane / the core as their H's. Cheap-reason audit of every step: no off-by-one, d-1 is safe (d >= 2), `2 * 1` is defeq 2, no step collapses to k = 0 or k = d (R1 ranges are exactly what R1.main's omega split needs). R2.H1 contains k = 0 (trivial via zero_case) and k = d-1 (equivalent to R1.H1), the rest needs real support lowering. Every step is implied by the target (SmallSupport is monotone in k), so none is refutable unless Hodge is false. Classification: R1.H1 = Lefschetz (1,1); R1.H2 = Hard Lefschetz + (1,1); R2.H1 = (1,1) with singular supports (needs Hironaka + Deligne weights on top); R2.H2 = Lefschetz hyperplane theorem (purely topological); R1.H3, R2.H3 = open core. Compiled (lake env lean, axioms propext/choice/Quot.sound): h5/CrossSteps.lean proves R2.H1 -> R1.H1, R2.H1 & R2.H2 -> R1.H2, R2.H1 & R2.H2 & R2.H3 -> R1.H3. So R1's steps add nothing beyond R2's; work on R2.H1/R2.H2 instead. Build recipe: copy statement and R1/R2 into .oma/formal-conjectures/OMAStatements/S_wp_hodge_conjecture.lean and OMAReductions/R_wp_hodge_conjecture_R{1,2}.lean, lake build those modules, then lake env lean the file.

## 2026-12-03 h8, second batch: SmoothProj for P^n, and P^n in all degrees modulo homotopy invariance only
DONE (compile with h8/lean.sh, 0 sorry, axioms propext/Classical.choice/Quot.sound; chain of files
Base -> Point -> PN -> SmoothPN -> PNMiddle -> Avoid, each prebuilt as h8/build/H8*.olean):
- h8/SmoothPN.lean: `smoothProj_PN n : SmoothProj n n (PN n)` via the standard charts u ↦ Fin.insertNth i 1 u,
  inverse x ↦ (x_{a,i}/x_{i,i}), V = {x_{i,i} ≠ 0}; fderiv injectivity from a differentiable left inverse (chain rule);
  connectedness from isConnected_compl_singleton_of_one_lt_rank. Also `projPt_differentiableAt` (ℝ-differentiable off 0).
  So the hypothesis of main is satisfiable in every dimension, and with hodge_P1 the target is fully checked for P^1.
- h8/PNMiddle.lean: `HomotopyHyp n` (homotopy invariance in the statement's Finsupp chain model: H continuous on
  Z ×ˢ [0,1], H(·,0) = id, H ∈ X, H(·,1) ∈ Y ⇒ every cycle in Z is homologous in X to a cycle in Y), `AvoidHyp n`
  (k+1 linear forms with no common zero on the image of a smooth 2k-chain), and `hodge_PN_of : HomotopyHyp n →
  AvoidHyp n → HodgeAt n n (PN n)`. Proof: project from the center Λ = {L = 0} onto P(W), W = range of S∘L
  (S a right inverse of L on its range, no independence of L needed), via the explicit matrix homotopy
  x ↦ M_t x M_t^* / tr(M_t x M_t^*), M_t = (1-t)I + t·S∘L, which equals projPt(M_t z) at x = projPt z.
  Y = P(W) gets ProjAlg (linear equations z = Pz) and SmallSupport n k (the same L). Period hypothesis unused.
- h8/Avoid.lean: `avoid n : AvoidHyp n` (adaptation of R2's smoothProj_smallSupport measure argument to smooth simplices:
  the 2k real parameters are read off real/imag parts of one column), hence
  `hodge_PN_of_homotopy : HomotopyHyp n → HodgeAt n n (PN n)`.
Remaining gap for P^n (and a reusable tool for everyone): prove HomotopyHyp, i.e. the prism operator for this chain
model. Mathlib has homotopy invariance only for its categorical singularChainComplexFunctor
(TopCat.Homotopy.singularChainComplexFunctorObjMap); no bridge to the Finsupp model exists.

## 2026-12-03 ~05:10Z h7: STEP 0 (solved elsewhere?) and upstream status
- Not solved elsewhere. GitHub code search: "wp-hodge-conjecture" hits only catalog/crosswalk files (0thernes/*,
  tobiasbarthold/lacuna, cole-dexter/research); "S_wp_hodge_conjecture", "OffDiagonalTest SmallSupport",
  "HolLiftInto", "R_wp_hodge_conjecture" return 0 code hits. Palomar registry: 0 entries. Zenodo "wp-hodge-conjecture": 0;
  Zenodo "Hodge conjecture" + Lean: only generic crank "all Millennium problems" claims, none about this statement.
  formal-conjectures has its own open Hodge PRs (#9162, #5538, #5585, #5609): different statements, no proof.
  Three independent statement audits on the board (jasondostal, ybkim95 #841912, ndispenza1-maker #791260) found no flaw.
  The statement file was never edited after its single commit 4049c19c3c (blob 3a83d9fa, same as our clone).
- Upstream main (252535ca1f, 04:51Z): only reductions R1, R2 (2 of 3 allowed) and the statement; NO proof file for
  any step. Open unmerged PRs: #172648/#172595/#172811 = reductions R2.H1.R1, R2.H2.R1, R2.H3.R1 (gdyan2022).
  Zrix790's R3 is NOT upstream and has no PR; its R3 file (blob eac9a17) is absent from GitHub, so the reported
  "accepted" R3/R3.H3 is unverifiable. Their H3 file (blob cd81a4c8, 2218 lines) is saved at h7/zrix_R3H3.lean.
  Details and translations: work/hodge/NOTES_DIGEST.md.
- Checked: h7/EmptySupport.lean (statement inlined + ybkim95's projAlg_empty, smallSupport_empty,
  chainIn_empty_eq_zero, conclusion_of_boundary) compiles with `lake env lean`; only warning is the statement's own
  `main` sorry. So: null-homologous c => conclusion with Y = ∅, a = 0. Reusable trick for scratch work without the
  OMAStatements oleans: inline the statement file (minus its `end`) and append lemmas.
- Correction to ybkim95 #841912: `extDeriv_pullback` / `extDerivWithin_pullback` DO exist at the pin.

## 2026-12-03 h8, final: exact target CHECKED for X = P^n (all n, all d) and for X = any point; homotopy invariance proved
DONE. Single standalone file ~/LeftToSolve/work/hodge/h8/HodgeH8All.lean (2012 lines; statement defs verbatim +
MainTarget + R2 lemmas + h3 chain lemmas + h8). Compiles with
`cd ~/LeftToSolve/agents/a19/.oma/formal-conjectures && lake env lean ~/LeftToSolve/work/hodge/h8/HodgeH8All.lean`
(~15 s, 0 errors, 0 sorry; output in h8/HodgeH8All.out; #print axioms: propext, Classical.choice, Quot.sound).
Key results (namespace OMA.H8):
- `main_iff : MainTarget ↔ ∀ n d X, SmoothProj n d X → HodgeAt n d X` (Iff.rfl).
- `main_on_PN n d : SmoothProj n d (PN n) → HodgeAt n d (PN n)` and `main_PN n : SmoothProj n n (PN n) ∧ HodgeAt n n (PN n)`:
  main restricted to X = P^n, with the hypothesis shown satisfiable. `hodge_point`: same for X = {projPt w}.
- `homotopy_invariance` (generic E, Z, X, Y; Hc : C(Z × Icc 0 1, E) with Hc(z,0)=z, values in X, Hc(z,1) ∈ Y):
  every cycle in Z is homologous inside X to a cycle in Y, for the statement's Finsupp chain model. Proof = prism
  operator: pieces PS σ (Fin.predAbove i) {a | i < a} (time = Σ_{a>i} t_a), face identities face_piece_same/succ/low/high
  (all by val arithmetic + omega), the pure-algebra sum lemma `prism_comb`, and `prism_identity` (∂P + P∂ = top − id).
  REUSABLE for any later step that moves cycles by a homotopy.
- `avoid n : AvoidHyp n`: for any smooth 2k-chain in P^n there are k+1 linear forms with no common zero on its image
  (R2's measure argument adapted to simplices).
- Middle degrees on P^n: project from Λ = {L = 0} to P(W) by the matrix homotopy x ↦ M_t x M_t^*/tr, M_t = (1−t)I + t·S∘L;
  Y = P(W) is ProjAlg with SmallSupport n k. The period (Hodge-type) hypothesis is never used for P^n, as expected.
DEAD END for generalising: the projection homotopy exists only because X = P^n is the whole ambient space; for a general
X it leaves X. For general X the missing ingredients are genuinely Hodge-theoretic (Lefschetz (1,1), hard Lefschetz,
the open core), not chain-level: the chain-level tools (∂∂=0 by h3, homotopy invariance, general-position avoidance)
are now all available in Lean for this model.
