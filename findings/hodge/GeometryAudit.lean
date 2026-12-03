import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# The rational Hodge conjecture

Source: https://en.wikipedia.org/wiki/Hodge_conjecture
Credit: @Hennyrick

We use the equivalent homological statement for a connected smooth projective
complex variety. The geometry, tangent-space type test, periods and supports
are defined below. No choice of cohomology theory or cycle-class map occurs
in the hypotheses. Every smooth projective variety admits a projective embedding.

For the type and periods, see P. Deligne, The Hodge Conjecture, pp. 45–46.
For the top homology of an algebraic support, see V. Ginzburg, Geometric
methods in the representation theory of Hecke algebras and quantum groups,
Proposition 1.1 (arXiv:math/9802004).
-/

namespace OMA.S_wp_hodge_conjecture

open MeasureTheory
open scoped BigOperators

/-- The ambient complex matrix space. The projective point of a nonzero homogeneous
vector is the Hermitian orthogonal projector onto the complex line that it spans. -/
abbrev HSpace (n : ℕ) := (Fin (n + 1) × Fin (n + 1)) → ℂ

noncomputable def projPt {n : ℕ} (z : Fin (n + 1) → ℂ) : HSpace n :=
  fun ij => z ij.1 * star (z ij.2) / (∑ j, z j * star (z j))

/-- A projective algebraic set is the common zero locus of homogeneous polynomials.
The vector 0 does not represent a point of projective space. -/
def ProjAlg (n : ℕ) (X : Set (HSpace n)) : Prop :=
  ∃ equations : Set (MvPolynomial (Fin (n + 1)) ℂ),
    (∀ f ∈ equations, ∃ e : ℕ, f.IsHomogeneous e) ∧
    ∀ x, x ∈ X ↔ ∃ z : Fin (n + 1) → ℂ, z ≠ 0 ∧ projPt z = x ∧
      ∀ f ∈ equations, MvPolynomial.eval z f = 0

/-- A projective algebraic set has complex dimension at most k precisely when
some k+1 hyperplanes have no common point on it (projective dimension theorem
and generic hyperplane sections). This includes empty supports. -/
def SmallSupport (n k : ℕ) (Y : Set (HSpace n)) : Prop :=
  ProjAlg n Y ∧
  ∃ L : Fin (k + 1) → Fin (n + 1) → ℂ,
    ∀ z : Fin (n + 1) → ℂ, z ≠ 0 → projPt z ∈ Y →
      ∃ j, (∑ i, L j i * z i) ≠ 0

abbrev HChartSpace (d : ℕ) := Fin d → ℂ

/-- Holomorphic homogeneous coordinates on an open subset of complex affine space. -/
def HolLiftInto {n d : ℕ} (X : Set (HSpace n)) (U : Set (HChartSpace d))
    (g : HChartSpace d → (Fin (n + 1) → ℂ)) : Prop :=
  IsOpen U ∧ DifferentiableOn ℂ g U ∧
    ∀ u ∈ U, g u ≠ 0 ∧ projPt (g u) ∈ X

/-- A chart is a complex immersion inducing a homeomorphism onto an open subset of X.
The inverse only needs to be continuous on that subset. Local lifts of genuine charts
exist by normalising one nonzero homogeneous coordinate. The rank and topology
conditions preclude singular or multiply covered parametrisations. -/
def SmoothProj (n d : ℕ) (X : Set (HSpace n)) : Prop :=
  ProjAlg n X ∧ IsConnected X ∧ ∀ x ∈ X,
    ∃ (U : Set (HChartSpace d)) (V : Set (HSpace n))
      (g : HChartSpace d → (Fin (n + 1) → ℂ)) (h : HSpace n → HChartSpace d),
      HolLiftInto X U g ∧ IsOpen V ∧ x ∈ V ∧
      (fun u => projPt (g u)) '' U = X ∩ V ∧
      ContinuousOn h (X ∩ V) ∧ (∀ u ∈ U, h (projPt (g u)) = u) ∧
      ∀ u ∈ U, Function.Injective (fderiv ℝ (fun t => projPt (g t)) u)

abbrev AmbientForm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ℕ) :=
  E → E [⋀^Fin m]→L[ℝ] ℂ

/-- Differential forms on a closed embedded manifold extend smoothly to the ambient
space. Closedness is imposed only on tangent vectors. A form of total degree 2k
has type (a,b) exactly when rotation of all its tangent arguments by z on the unit
circle multiplies its value by z^a times the conjugate of z to the power b.
Holomorphic lifts are enough to test both conditions, since they include local charts. -/
def OffDiagonalTest {n : ℕ} (X : Set (HSpace n)) (d k : ℕ)
    (ω : AmbientForm (HSpace n) (2 * k)) : Prop :=
  (∀ r : ℕ, ContDiff ℝ r ω) ∧
  ∃ a b : ℕ, a + b = 2 * k ∧ a ≠ b ∧
    ∀ (U : Set (HChartSpace d)) (g : HChartSpace d → (Fin (n + 1) → ℂ)),
      HolLiftInto X U g → ∀ u ∈ U,
        let f := fun t => projPt (g t)
        let D := fderiv ℝ f u
        (∀ v : Fin (2 * k + 1) → HChartSpace d,
          extDeriv ω (f u) (fun j => D (v j)) = 0) ∧
        ∀ (z : ℂ), ‖z‖ = 1 → ∀ v : Fin (2 * k) → HChartSpace d,
          ω (f u) (fun j => D (z • v j)) =
            (z ^ a * (star z) ^ b) * ω (f u) (fun j => D (v j))

-- The affine integration coordinates omit barycentric coordinate zero.
abbrev Param (k : ℕ) := Fin k → ℝ

def stdSimplex (k : ℕ) : Set (Param k) :=
  {u | (∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ 1}

abbrev BarySimplex (k : ℕ) := ↥(_root_.stdSimplex ℝ (Fin (k + 1)))

abbrev Simplex (k : ℕ) (E : Type*) [TopologicalSpace E] := C(BarySimplex k, E)

abbrev Chain (k : ℕ) (E : Type*) [TopologicalSpace E] := Simplex k E →₀ ℚ

def ChainIn {k : ℕ} {E : Type*} [TopologicalSpace E] (X : Set E) (c : Chain k E) : Prop :=
  ∀ s, c s ≠ 0 → ∀ t, s t ∈ X

-- Push barycentric weights along the unique order-preserving injection skipping i.
noncomputable def simplexFace {k : ℕ} {E : Type*} [TopologicalSpace E]
    (s : Simplex (k + 1) E) (i : Fin (k + 2)) : Simplex k E :=
  s.comp ⟨_root_.stdSimplex.map i.succAbove, _root_.stdSimplex.continuous_map i.succAbove⟩

noncomputable def boundary (k : ℕ) {E : Type*} [TopologicalSpace E] :
    Chain (k + 1) E →ₗ[ℚ] Chain k E :=
  Finsupp.linearCombination ℚ (fun s =>
    ∑ i : Fin (k + 2), Finsupp.single (simplexFace s i) ((-1 : ℚ) ^ i.val))

def IsCycle {E : Type*} [TopologicalSpace E] {k : ℕ} (c : Chain k E) : Prop :=
  match k, c with
  | 0, _ => True
  | j + 1, a => boundary j a = 0

def IsSmoothSimplex {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Simplex k E) : Prop :=
  ∃ g : Param k → E, (∀ r : ℕ, ContDiff ℝ r g) ∧
    ∀ t : BarySimplex k, g (fun i => t.val i.succ) = s t

def IsSmoothChain {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : Chain k E) : Prop :=
  ∀ s, c s ≠ 0 → IsSmoothSimplex s

noncomputable def simplexExtension {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Simplex k E) : Param k → E := by
  classical
  exact if h : IsSmoothSimplex s then Classical.choose h else fun _ => 0

-- Affine coordinates t_i are the barycentric coordinates at vertices 1,...,j.
-- The tangent vectors below are the oriented coordinate basis of the simplex.
noncomputable def simplexPeriod {n j : ℕ} (ω : AmbientForm (HSpace n) j)
    (s : Simplex j (HSpace n)) : ℂ :=
  let g := simplexExtension s
  ∫ t in stdSimplex j, ω (g t) (fun i => fderiv ℝ g t (Pi.single i (1 : ℝ)))

noncomputable def period {n j : ℕ} (ω : AmbientForm (HSpace n) j)
    (c : Chain j (HSpace n)) : ℂ :=
  c.sum fun s q => (q : ℂ) * simplexPeriod ω s


/-! Adversarial audit lemmas (h1). -/


/-- Empty equation set gives the whole projective space. -/
theorem projAlg_univ (n : ℕ) :
    ProjAlg n {x | ∃ z : Fin (n + 1) → ℂ, z ≠ 0 ∧ projPt z = x} :=
  ⟨∅, by simp, fun x => by simp⟩

/-- Equation 1 gives the empty set. -/
theorem projAlg_empty (n : ℕ) : ProjAlg n (∅ : Set (HSpace n)) :=
  ⟨{1}, by simpa using ⟨0, MvPolynomial.isHomogeneous_one _ _⟩, fun x => by simp⟩

theorem smallSupport_empty (n k : ℕ) : SmallSupport n k (∅ : Set (HSpace n)) :=
  ⟨projAlg_empty n, fun _ _ => 0, fun z _ h => absurd h (Set.notMem_empty _)⟩

/-- For k ≥ n every projective algebraic set is a small support (coordinate functionals). -/
theorem smallSupport_of_le {n k : ℕ} (hnk : n ≤ k) {Y : Set (HSpace n)} (hY : ProjAlg n Y) :
    SmallSupport n k Y := by
  refine ⟨hY, fun j i => if (j : ℕ) = i then 1 else 0, fun z hz _ => ?_⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
  refine ⟨⟨i, by omega⟩, ?_⟩
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single i]
  · simpa using hi
  · intro b _ hb; simp only [Fin.val_eq_val, ite_eq_right_iff]; intro h; exact absurd h.symm hb
  · simp

/-- In degree 0 no form passes the off-diagonal test, so the period hypothesis is vacuous. -/
theorem not_offDiagonalTest_zero {n d : ℕ} (X : Set (HSpace n)) (ω : AmbientForm (HSpace n) (2 * 0)) :
    ¬ OffDiagonalTest X d 0 ω := by
  rintro ⟨-, a, b, hab, hne, -⟩
  omega

theorem normSq_sum_ne_zero {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
    (∑ j, z j * star (z j)) ≠ 0 := by
  have : ∀ j, z j * star (z j) = ((Complex.normSq (z j) : ℝ) : ℂ) := fun j => by
    rw [Complex.normSq_eq_conj_mul_self]; simp [mul_comm]
  simp_rw [this]
  rw [← Complex.ofReal_sum, Complex.ofReal_ne_zero]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
  refine ne_of_gt (lt_of_lt_of_le (Complex.normSq_pos.mpr hi) ?_)
  exact Finset.single_le_sum (f := fun j => Complex.normSq (z j)) (fun j _ => Complex.normSq_nonneg _)
    (Finset.mem_univ i)

/-- Diagonal entry of projPt vanishes exactly at vanishing coordinates. -/
theorem projPt_diag_ne_zero {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) (i : Fin (n + 1)) :
    projPt z (i, i) ≠ 0 ↔ z i ≠ 0 := by
  simp only [projPt, ne_eq, div_eq_zero_iff, normSq_sum_ne_zero hz, or_false, mul_eq_zero,
    star_eq_zero, or_self]

/-- A single projective point that is a projective algebraic set is a small support for k = 0. -/
theorem smallSupport_zero_singleton {n : ℕ} {w : Fin (n + 1) → ℂ} (hw : w ≠ 0)
    (hY : ProjAlg n {projPt w}) : SmallSupport n 0 {projPt w} := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
  refine ⟨hY, fun _ j => if j = i then 1 else 0, fun z hz hzY => ⟨0, ?_⟩⟩
  have hzi : z i ≠ 0 := by
    rw [← projPt_diag_ne_zero hz, Set.mem_singleton_iff.mp hzY, projPt_diag_ne_zero hw]; exact hi
  simpa using hzi

theorem smoothProj_nonempty {n d : ℕ} {X : Set (HSpace n)} (h : SmoothProj n d X) : X.Nonempty :=
  h.2.1.nonempty

/-- d = 0 forces X to be a single point. -/
theorem smoothProj_zero_singleton {n : ℕ} {X : Set (HSpace n)} (h : SmoothProj n 0 X) :
    ∃ x, X = {x} := by
  obtain ⟨-, hconn, hch⟩ := h
  obtain ⟨x, hx⟩ := hconn.nonempty
  refine ⟨x, ?_⟩
  obtain ⟨U, V, g, hh, hl, hV, hxV, himg, -⟩ := hch x hx
  have hXV : X ∩ V = {x} := by
    apply Set.Subsingleton.eq_singleton_of_mem
    · rw [← himg]; exact (Set.subsingleton_of_subsingleton).image _
    · exact ⟨hx, hxV⟩
  have hsub : X ⊆ V := by
    rcases isPreconnected_iff_subset_of_disjoint.mp hconn.isPreconnected V {x}ᶜ hV
      isOpen_compl_singleton (fun y _ => by
        by_cases hy : y = x
        · exact Or.inl (hy ▸ hxV)
        · exact Or.inr hy)
      (by
        ext y; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro hyX hyV hyx
        have : y ∈ X ∩ V := ⟨hyX, hyV⟩
        rw [hXV] at this; exact hyx this) with h | h
    · exact h
    · exact absurd (h hx) (by simp)
  rw [← hXV, Set.inter_eq_left.mpr hsub]

/-- The exact target holds when d = 0. -/
theorem main_d_zero :
    ∀ (n : ℕ) (X : Set (HSpace n)), SmoothProj n 0 X →
    ∀ k : ℕ, k ≤ 0 →
    ∀ c : Chain (2 * k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
    (∀ ω : AmbientForm (HSpace n) (2 * k), OffDiagonalTest X 0 k ω → period ω c = 0) →
    ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧
      ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
        ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a := by
  intro n X hX k hk c hc _ hcyc _
  obtain rfl : k = 0 := by omega
  obtain ⟨x, rfl⟩ := smoothProj_zero_singleton hX
  have hxX : x ∈ ({x} : Set (HSpace n)) := rfl
  obtain ⟨equations, -, hmem⟩ := hX.1
  obtain ⟨w, hw, hwx, -⟩ := (hmem x).mp hxX
  subst hwx
  refine ⟨{projPt w}, subset_rfl, smallSupport_zero_singleton hw hX.1, c, hc, hcyc, 0,
    fun s hs => absurd rfl hs, by simp⟩


theorem projPt_zero_dim {z : Fin (0 + 1) → ℂ} (hz : z ≠ 0) : projPt z = fun _ => 1 := by
  funext ij
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := ij
  obtain rfl : i = 0 := by omega
  obtain rfl : j = 0 := by omega
  have h0 := normSq_sum_ne_zero hz
  have e1 : (⟨0, hi⟩ : Fin (0+1)) = 0 := rfl
  have e2 : (⟨0, hj⟩ : Fin (0+1)) = 0 := rfl
  simp only [projPt, e1, e2]
  rw [Fin.sum_univ_one] at h0 ⊢
  exact div_self h0

/-- n = 0 forces d = 0. -/
theorem smoothProj_n_zero {d : ℕ} {X : Set (HSpace 0)} (h : SmoothProj 0 d X) : d = 0 := by
  obtain ⟨x, hx⟩ := h.2.1.nonempty
  obtain ⟨U, V, g, h, ⟨hU, -, hg⟩, hV, hxV, himg, -, -, hinj⟩ := h.2.2 x hx
  obtain ⟨u, hu, -⟩ : x ∈ (fun u => projPt (g u)) '' U := himg ▸ ⟨hx, hxV⟩
  have heq : (fun t => projPt (g t)) =ᶠ[nhds u] fun _ => fun _ => (1 : ℂ) :=
    Filter.eventually_of_mem (hU.mem_nhds hu) fun t ht => projPt_zero_dim (hg t ht).1
  have hD := hinj u hu
  rw [heq.fderiv_eq] at hD
  have h0 : fderiv ℝ (fun _ : HChartSpace d => fun _ : Fin (0+1) × Fin (0+1) => (1:ℂ)) u = 0 :=
    fderiv_const_apply _
  rw [h0] at hD
  by_contra hd
  have e : (Pi.single (⟨0, by omega⟩ : Fin d) (1 : ℂ)) = 0 := hD (by simp)
  have := congrFun e ⟨0, by omega⟩
  simp at this

/-- The exact target holds when n = 0. -/
theorem main_n_zero :
    ∀ (d : ℕ) (X : Set (HSpace 0)), SmoothProj 0 d X →
    ∀ k : ℕ, k ≤ d →
    ∀ c : Chain (2 * k) (HSpace 0), ChainIn X c → IsSmoothChain c → IsCycle c →
    (∀ ω : AmbientForm (HSpace 0) (2 * k), OffDiagonalTest X d k ω → period ω c = 0) →
    ∃ Y : Set (HSpace 0), Y ⊆ X ∧ SmallSupport 0 k Y ∧
      ∃ a : Chain (2 * k) (HSpace 0), ChainIn Y a ∧ IsCycle a ∧
        ∃ b : Chain (2 * k + 1) (HSpace 0), ChainIn X b ∧ boundary (2 * k) b = c - a := by
  intro d X hX
  obtain rfl := smoothProj_n_zero hX
  exact main_d_zero 0 X hX


theorem projPt_smul {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) {c : ℂ} (hc : c ≠ 0) :
    projPt (c • z) = projPt z := by
  funext ij
  have h0 := normSq_sum_ne_zero hz
  have hc' : c * star c ≠ 0 := mul_ne_zero hc (star_ne_zero.mpr hc)
  simp only [projPt, Pi.smul_apply, smul_eq_mul, star_mul']
  have : ∑ j, c * z j * (star c * star (z j)) = c * star c * ∑ j, z j * star (z j) := by
    rw [Finset.mul_sum]; congr 1; ext j; ring
  rw [this, div_eq_div_iff (mul_ne_zero hc' h0) h0]
  ring

theorem projPt_differentiableAt {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) :
    DifferentiableAt ℝ (projPt (n := n)) z := by
  have hst : ∀ i : Fin (n + 1), DifferentiableAt ℝ (fun w : Fin (n + 1) → ℂ => star (w i)) z :=
    fun i => (Complex.conjCLE.toContinuousLinearMap.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℂ) i)).differentiableAt
  have hco : ∀ i : Fin (n + 1), DifferentiableAt ℝ (fun w : Fin (n + 1) → ℂ => w i) z :=
    fun i => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℂ) i).differentiableAt
  rw [differentiableAt_pi]
  intro ij
  unfold projPt
  simp only [div_eq_mul_inv]
  refine ((hco _).mul (hst _)).mul (DifferentiableAt.fun_inv ?_ (normSq_sum_ne_zero hz))
  exact DifferentiableAt.fun_sum fun j _ => (hco j).mul (hst j)

theorem fderiv_projPt_smul_self {n : ℕ} {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) (c : ℂ) :
    fderiv ℝ projPt z (c • z) = 0 := by
  let ℓ : ℝ → (Fin (n + 1) → ℂ) := fun s => z + s • (c • z)
  have hℓ' : HasDerivAt (fun s : ℝ => z + s • (c • z)) (c • z) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (c • z)).const_add z
  have hℓ : HasDerivAt ℓ (c • z) 0 := hℓ'
  have hℓ0 : ℓ 0 = z := by simp [ℓ]
  have hP : HasFDerivAt projPt (fderiv ℝ projPt z) (ℓ 0) := by
    rw [hℓ0]; exact (projPt_differentiableAt hz).hasFDerivAt
  have h1 : HasDerivAt (projPt ∘ ℓ) (fderiv ℝ projPt z (c • z)) 0 :=
    hP.comp_hasDerivAt (0 : ℝ) hℓ
  have hev : ∀ᶠ s : ℝ in nhds (0 : ℝ), (1 : ℂ) + ((s : ℝ) : ℂ) * c ≠ 0 := by
    have hc : Continuous fun s : ℝ => (1 : ℂ) + (s : ℂ) * c := by fun_prop
    have h10 : (1 : ℂ) + ((0 : ℝ) : ℂ) * c ≠ 0 := by simp
    exact ContinuousAt.eventually_ne (g := fun s : ℝ => (1 : ℂ) + (s : ℂ) * c) hc.continuousAt h10
  have h2 : (projPt ∘ ℓ) =ᶠ[nhds 0] fun _ => projPt z := by
    filter_upwards [hev] with s hs
    have : ℓ s = ((1 : ℂ) + (s : ℂ) * c) • z := by
      funext i; simp only [ℓ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.real_smul]; ring
    simp only [Function.comp_apply, this, projPt_smul hz hs]
  exact (h1.congr_of_eventuallyEq h2.symm).unique (hasDerivAt_const _ _)

/-- The chart dimension of SmoothProj is at most n. -/
theorem smoothProj_le {n d : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X) : d ≤ n := by
  obtain ⟨x, hx⟩ := hX.2.1.nonempty
  obtain ⟨U, V, g, h, ⟨hU, hgd, hg⟩, hV, hxV, himg, -, -, hinj⟩ := hX.2.2 x hx
  obtain ⟨u, hu, -⟩ : x ∈ (fun u => projPt (g u)) '' U := himg ▸ ⟨hx, hxV⟩
  have hgu := (hg u hu).1
  have hgdiff : DifferentiableAt ℂ g u := hgd.differentiableAt (hU.mem_nhds hu)
  have hcomp : fderiv ℝ (fun t => projPt (g t)) u =
      (fderiv ℝ projPt (g u)).comp ((fderiv ℂ g u).restrictScalars ℝ) :=
    ((projPt_differentiableAt hgu).hasFDerivAt.comp u
      (hgdiff.hasFDerivAt.restrictScalars ℝ)).fderiv
  by_contra hlt
  rw [not_le] at hlt
  let Q : (Fin d → ℂ) →ₗ[ℂ] ((Fin (n + 1) → ℂ) ⧸ Submodule.span ℂ {g u}) :=
    (Submodule.span ℂ {g u}).mkQ ∘ₗ ((fderiv ℂ g u : (Fin d → ℂ) →L[ℂ] _) : (Fin d → ℂ) →ₗ[ℂ] _)
  have hrank : Module.finrank ℂ ((Fin (n + 1) → ℂ) ⧸ Submodule.span ℂ {g u}) <
      Module.finrank ℂ (Fin d → ℂ) := by
    have := Submodule.finrank_quotient_add_finrank (Submodule.span ℂ {g u})
    rw [finrank_span_singleton hgu, Module.finrank_fin_fun] at this
    rw [Module.finrank_fin_fun]; omega
  obtain ⟨v, hvker, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f := Q) hrank)
  have hmem : fderiv ℂ g u v ∈ Submodule.span ℂ {g u} := by
    rw [LinearMap.mem_ker] at hvker
    simpa [Q, Submodule.Quotient.mk_eq_zero] using hvker
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  apply hv0
  apply hinj u hu
  rw [hcomp, map_zero, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ← hc]
  exact fderiv_projPt_smul_self hgu c


/-- SmallSupport detects dimension on the whole space: P^n is small only for k ≥ n. -/
theorem smallSupport_univ_iff {n k : ℕ} :
    SmallSupport n k {x | ∃ z : Fin (n + 1) → ℂ, z ≠ 0 ∧ projPt z = x} ↔ n ≤ k := by
  constructor
  · rintro ⟨-, L, hL⟩
    by_contra hlt
    rw [not_le] at hlt
    let M : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (k + 1) → ℂ) :=
      { toFun := fun z j => ∑ i, L j i * z i
        map_add' := fun a b => by funext j; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c a => by
          funext j; simp [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring }
    have hrank : Module.finrank ℂ (Fin (k + 1) → ℂ) < Module.finrank ℂ (Fin (n + 1) → ℂ) := by
      simp only [Module.finrank_fin_fun]; omega
    obtain ⟨z, hzker, hz0⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f := M) hrank)
    obtain ⟨j, hj⟩ := hL z hz0 ⟨z, hz0, rfl⟩
    exact hj (congrFun (LinearMap.mem_ker.mp hzker) j)
  · intro h; exact smallSupport_of_le h (projAlg_univ n)

end OMA.S_wp_hodge_conjecture

#print axioms OMA.S_wp_hodge_conjecture.smallSupport_univ_iff
#print axioms OMA.S_wp_hodge_conjecture.main_d_zero
#print axioms OMA.S_wp_hodge_conjecture.main_n_zero
#print axioms OMA.S_wp_hodge_conjecture.smoothProj_le
#print axioms OMA.S_wp_hodge_conjecture.smoothProj_zero_singleton
#print axioms OMA.S_wp_hodge_conjecture.smallSupport_of_le
#print axioms OMA.S_wp_hodge_conjecture.smallSupport_zero_singleton
#print axioms OMA.S_wp_hodge_conjecture.not_offDiagonalTest_zero
