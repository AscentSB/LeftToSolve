import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Algebra.BigOperators.Intervals

-- h8 (Hodge team): the exact target of OMA.S_wp_hodge_conjecture.main for X = a point and X = P^n.
-- Statement definitions copied verbatim from statements/wp-hodge-conjecture.lean; MainTarget is `main` as a Prop.
-- Reuses lemmas of reductions/wp-hodge-conjecture.R2.lean (credits inside) and h3's chain lemmas.
-- ===== from Base.lean =====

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


/-- The exact statement of `main`, verbatim. -/
def MainTarget : Prop :=
    ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
    ∀ k : ℕ, k ≤ d →
    ∀ c : Chain (2 * k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
    (∀ ω : AmbientForm (HSpace n) (2 * k), OffDiagonalTest X d k ω → period ω c = 0) →
    ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧
      ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
        ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a

end OMA.S_wp_hodge_conjecture
namespace OMA.R_wp_hodge_conjecture_R2

open OMA.S_wp_hodge_conjecture
open MeasureTheory Set
open scoped BigOperators

/-- Lefschetz (1,1) with supports: a Hodge 2k-cycle carried by an algebraic set of dimension ≤ k+1 is algebraic.
(Y = X, k + 1 = d is the usual Lefschetz (1,1) theorem.) -/
def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  ∀ k : ℕ, k + 1 ≤ d →
  ∀ c : Chain (2 * k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
  (∀ ω : AmbientForm (HSpace n) (2 * k), OffDiagonalTest X d k ω → period ω c = 0) →
  (∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n (k + 1) Y ∧
    ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a) →
  ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧
    ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a

/-- Lefschetz hyperplane theorem, support form: below the middle every 2k-cycle (Hodge or not) is homologous
to a cycle carried by an algebraic set of dimension ≤ 2k. No differential forms appear. -/
def H2 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  ∀ k : ℕ, 1 ≤ k → 2 * k < d →
  ∀ c : Chain (2 * k) (HSpace n), ChainIn X c → IsCycle c →
  ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n (2 * k) Y ∧
    ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a

/-- The open core: support lowering for Hodge classes, one dimension at a time, from j+1 to j,
for k + 1 ≤ j and j + 1 ≤ min(d, 2k). -/
def H3 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X →
  ∀ k j : ℕ, k + 1 ≤ j → j + 1 ≤ d → j + 1 ≤ 2 * k →
  ∀ c : Chain (2 * k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
  (∀ ω : AmbientForm (HSpace n) (2 * k), OffDiagonalTest X d k ω → period ω c = 0) →
  (∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n (j + 1) Y ∧
    ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a) →
  ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n j Y ∧
    ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a


theorem chainIn_add {j : ℕ} {E : Type*} [TopologicalSpace E] {X : Set E} {b e : Chain j E}
    (hb : ChainIn X b) (he : ChainIn X e) : ChainIn X (b + e) := by
  intro s hs t
  by_cases h : b s = 0
  · have h' : e s ≠ 0 := by
      intro h'
      apply hs
      rw [Finsupp.add_apply, h, h', add_zero]
    exact he s h' t
  · exact hb s h t

theorem chainIn_mono {j : ℕ} {E : Type*} [TopologicalSpace E] {X Z : Set E} {b : Chain j E}
    (h : X ⊆ Z) (hb : ChainIn X b) : ChainIn Z b := fun s hs t => h (hb s hs t)

section Basic
variable {E : Type*} [TopologicalSpace E]

theorem chainIn_zero' {k : ℕ} (X : Set E) : ChainIn X (0 : Chain k E) := by
  intro s hs
  exact absurd rfl hs

theorem chainIn_mono' {k : ℕ} {X Y : Set E} (h : X ⊆ Y) {c : Chain k E} (hc : ChainIn X c) :
    ChainIn Y c := fun s hs t => h (hc s hs t)

theorem isCycle_zero' {k : ℕ} : IsCycle (0 : Chain k E) := by
  cases k with
  | zero => trivial
  | succ j => exact (map_zero (boundary j) : boundary j (0 : Chain (j + 1) E) = 0)

end Basic

section Projective

theorem normSum_ne_zero' {n : ℕ} {w : Fin (n + 1) → ℂ} (hw : w ≠ 0) :
    (∑ j, w j * star (w j)) ≠ 0 := by
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have hp : 0 < ∑ j, Complex.normSq (w j) := Finset.sum_pos'
    (fun j _ => Complex.normSq_nonneg _) ⟨i, Finset.mem_univ _, Complex.normSq_pos.mpr hi⟩
  intro h0
  have hre : (∑ j, w j * star (w j)) = ((∑ j, Complex.normSq (w j) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Complex.star_def, Complex.mul_conj]
  rw [hre, Complex.ofReal_eq_zero] at h0
  exact hp.ne' h0

theorem dot_projPt_col {n : ℕ} (z L : Fin (n + 1) → ℂ) (t : Fin (n + 1)) :
    (∑ i, L i * projPt z (i, t)) = (∑ i, L i * z i) * star (z t) / (∑ j, z j * star (z j)) := by
  rw [Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [projPt]
  ring

/-- A linear equation vanishing at one lift vanishes at every lift of the same point. -/
theorem dot_eq_zero_of_projPt_eq {n : ℕ} {z w : Fin (n + 1) → ℂ} (hw : w ≠ 0)
    (he : projPt z = projPt w) (L : Fin (n + 1) → ℂ) (hz : ∑ i, L i * z i = 0) :
    ∑ i, L i * w i = 0 := by
  obtain ⟨t, ht⟩ : ∃ t, w t ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  have h : (∑ i, L i * projPt z (i, t)) = (∑ i, L i * projPt w (i, t)) := by rw [he]
  rw [dot_projPt_col, dot_projPt_col, hz, zero_mul, zero_div] at h
  have h2 := (div_eq_zero_iff.mp h.symm).resolve_right (normSum_ne_zero' hw)
  exact (mul_eq_zero.mp h2).resolve_right (star_ne_zero.mpr ht)

theorem projPt_smul {n : ℕ} (w : Fin (n + 1) → ℂ) {α : ℂ} (hα : α ≠ 0) :
    projPt (α • w) = projPt w := by
  funext ij
  simp only [projPt, Pi.smul_apply, smul_eq_mul, star_mul']
  have hα' : α * star α ≠ 0 := mul_ne_zero hα (star_ne_zero.mpr hα)
  have hden : ∑ j, α * w j * (star α * star (w j)) = (α * star α) * ∑ j, w j * star (w j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [hden, show α * w ij.1 * (star α * star (w ij.2)) = (α * star α) * (w ij.1 * star (w ij.2))
    by ring, mul_div_mul_left _ _ hα']

theorem projAlg_empty' (n : ℕ) : ProjAlg n ∅ := by
  refine ⟨{1}, ?_, ?_⟩
  · intro f hf
    rw [Set.mem_singleton_iff] at hf
    subst hf
    exact ⟨0, MvPolynomial.isHomogeneous_one _ _⟩
  · intro x
    constructor
    · intro h
      exact absurd h (Set.notMem_empty x)
    · rintro ⟨z, _, _, h⟩
      have h1 := h 1 (Set.mem_singleton 1)
      simp at h1

theorem projAlg_singleton {n : ℕ} {w : Fin (n + 1) → ℂ} (hw : w ≠ 0) : ProjAlg n {projPt w} := by
  refine ⟨Set.range (fun p : Fin (n + 1) × Fin (n + 1) =>
      MvPolynomial.C (w p.2) * MvPolynomial.X p.1 - MvPolynomial.C (w p.1) * MvPolynomial.X p.2),
    ?_, ?_⟩
  · rintro f ⟨⟨i, j⟩, rfl⟩
    exact ⟨1, ((MvPolynomial.isHomogeneous_X ℂ i).C_mul (w j)).sub
      ((MvPolynomial.isHomogeneous_X ℂ j).C_mul (w i))⟩
  · intro x
    rw [Set.mem_singleton_iff]
    constructor
    · rintro rfl
      refine ⟨w, hw, rfl, ?_⟩
      rintro _ ⟨⟨i, j⟩, rfl⟩
      simp only [map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
      ring
    · rintro ⟨z, hz, rfl, hall⟩
      obtain ⟨j₀, hj₀⟩ : ∃ j, w j ≠ 0 := by
        by_contra! h
        exact hw (funext h)
      have hrel : ∀ i, z i = (z j₀ / w j₀) * w i := by
        intro i
        have hij := hall _ ⟨(i, j₀), rfl⟩
        simp only [map_sub, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X] at hij
        rw [div_mul_eq_mul_div, eq_div_iff hj₀]
        linear_combination hij
      have hα : z j₀ / w j₀ ≠ 0 := by
        intro h0
        apply hz
        funext i
        rw [hrel i, h0, zero_mul, Pi.zero_apply]
      have hz' : z = (z j₀ / w j₀) • w := funext fun i => by
        rw [Pi.smul_apply, smul_eq_mul, ← hrel i]
      rw [hz', projPt_smul w hα]

theorem projAlg_union {n : ℕ} {A B : Set (HSpace n)} (hA : ProjAlg n A) (hB : ProjAlg n B) :
    ProjAlg n (A ∪ B) := by
  obtain ⟨E₁, hE₁h, hE₁⟩ := hA
  obtain ⟨E₂, hE₂h, hE₂⟩ := hB
  refine ⟨{h | ∃ f ∈ E₁, ∃ g ∈ E₂, h = f * g}, ?_, ?_⟩
  · rintro _ ⟨f, hf, g, hg, rfl⟩
    obtain ⟨e₁, he₁⟩ := hE₁h f hf
    obtain ⟨e₂, he₂⟩ := hE₂h g hg
    exact ⟨e₁ + e₂, he₁.mul he₂⟩
  · intro x
    constructor
    · rintro (hx | hx)
      · obtain ⟨z, hz, rfl, h1⟩ := (hE₁ x).mp hx
        refine ⟨z, hz, rfl, ?_⟩
        rintro _ ⟨f, hf, g, _, rfl⟩
        rw [map_mul, h1 f hf, zero_mul]
      · obtain ⟨z, hz, rfl, h2⟩ := (hE₂ x).mp hx
        refine ⟨z, hz, rfl, ?_⟩
        rintro _ ⟨f, _, g, hg, rfl⟩
        rw [map_mul, h2 g hg, mul_zero]
    · rintro ⟨z, hz, rfl, hall⟩
      by_cases h1 : ∀ f ∈ E₁, MvPolynomial.eval z f = 0
      · exact Or.inl ((hE₁ _).mpr ⟨z, hz, rfl, h1⟩)
      · push_neg at h1
        obtain ⟨f, hf, hfz⟩ := h1
        refine Or.inr ((hE₂ _).mpr ⟨z, hz, rfl, fun g hg => ?_⟩)
        have hfg := hall (f * g) ⟨f, hf, g, hg, rfl⟩
        rw [map_mul] at hfg
        exact (mul_eq_zero.mp hfg).resolve_left hfz

theorem projAlg_finset {n : ℕ} (S : Finset (HSpace n))
    (hS : ∀ y ∈ S, ∃ w : Fin (n + 1) → ℂ, w ≠ 0 ∧ projPt w = y) :
    ProjAlg n (S : Set (HSpace n)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using projAlg_empty' n
  | @insert y s _ ih =>
    rw [Finset.coe_insert, Set.insert_eq]
    obtain ⟨w, hw, rfl⟩ := hS y (Finset.mem_insert_self y s)
    exact projAlg_union (projAlg_singleton hw) (ih fun u hu => hS u (Finset.mem_insert_of_mem hu))

/-- One linear form avoiding finitely many nonzero vectors (proper subspaces are Haar-null). -/
theorem exists_dot_ne_zero {n : ℕ} (W : Finset (Fin (n + 1) → ℂ)) (hW : ∀ w ∈ W, w ≠ 0) :
    ∃ v : Fin (n + 1) → ℂ, ∀ w ∈ W, (∑ i, v i * w i) ≠ 0 := by
  classical
  let S : (Fin (n + 1) → ℂ) → Submodule ℝ (Fin (n + 1) → ℂ) := fun w =>
    { carrier := {v | ∑ i, v i * w i = 0}
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_setOf_eq, Pi.add_apply, add_mul, Finset.sum_add_distrib] at ha hb ⊢
        rw [ha, hb, add_zero]
      zero_mem' := by simp
      smul_mem' := by
        intro r a ha
        simp only [Set.mem_setOf_eq, Pi.smul_apply, Complex.real_smul, mul_assoc,
          ← Finset.mul_sum] at ha ⊢
        rw [ha, mul_zero] }
  have hS : ∀ w ∈ W, S w ≠ ⊤ := by
    intro w hw htop
    have hmem : (fun i => star (w i)) ∈ S w := by rw [htop]; trivial
    have h0 : ∑ i, star (w i) * w i = 0 := hmem
    apply normSum_ne_zero' (hW w hw)
    rw [← h0]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  have hnull : Measure.addHaar (⋃ w : W, (S w.1 : Set (Fin (n + 1) → ℂ))) = 0 :=
    measure_iUnion_null (fun w => Measure.addHaar_submodule _ _ (hS w.1 w.2))
  have hne : (⋃ w : W, (S w.1 : Set (Fin (n + 1) → ℂ))) ≠ Set.univ := by
    intro h
    rw [h] at hnull
    exact (NeZero.ne (Measure.addHaar (Set.univ : Set (Fin (n + 1) → ℂ)))) hnull
  obtain ⟨v, hv⟩ := Set.nonempty_compl.mpr hne
  exact ⟨v, fun w hw h => hv (Set.mem_iUnion.mpr ⟨⟨w, hw⟩, h⟩)⟩

end Projective

section ZeroCase

theorem baryZero_eq (t t' : BarySimplex 0) : t = t' := by
  haveI : Subsingleton (Fin (0 + 1)) :=
    ⟨fun a b => Fin.ext (by have := a.isLt; have := b.isLt; omega)⟩
  exact Subsingleton.elim t t'

/-- k = 0 (own proof). Y = the finite set of vertices, a = c, b = 0. -/
theorem zero_case_aux {n : ℕ} {X : Set (HSpace n)} (hXalg : ProjAlg n X)
    (c : Chain 0 (HSpace n)) (hcX : ChainIn X c) :
    ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n 0 Y ∧
      ∃ a : Chain 0 (HSpace n), ChainIn Y a ∧ IsCycle a ∧
        ∃ b : Chain (0 + 1) (HSpace n), ChainIn X b ∧ boundary 0 b = c - a := by
  classical
  let t0 : BarySimplex 0 := ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩
  let S : Finset (HSpace n) := c.support.image fun s => s t0
  have hSX : (S : Set (HSpace n)) ⊆ X := by
    intro y hy
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    exact hcX s (Finsupp.mem_support_iff.mp hs) t0
  have hrep : ∀ y ∈ S, ∃ w : Fin (n + 1) → ℂ, w ≠ 0 ∧ projPt w = y := by
    intro y hy
    obtain ⟨_, _, hAlg⟩ := hXalg
    obtain ⟨w, hw, hpw, _⟩ := (hAlg y).mp (hSX (Finset.mem_coe.mpr hy))
    exact ⟨w, hw, hpw⟩
  have hSalg : ProjAlg n (S : Set (HSpace n)) := projAlg_finset S hrep
  choose! r hr0 hrp using hrep
  obtain ⟨v, hv⟩ := exists_dot_ne_zero (S.image r) (by
    intro w hw
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hw
    exact hr0 y hy)
  refine ⟨(S : Set (HSpace n)), hSX, ⟨hSalg, fun _ => v, ?_⟩, c, ?_, trivial,
    0, chainIn_zero' X, by rw [map_zero, sub_self]⟩
  · intro z hz hzS
    refine ⟨0, fun h0 => ?_⟩
    have hy : projPt z ∈ S := Finset.mem_coe.mp hzS
    have hw := hv (r (projPt z)) (Finset.mem_image_of_mem r hy)
    exact hw (dot_eq_zero_of_projPt_eq (hr0 _ hy) (hrp _ hy).symm v h0)
  · intro s hs t
    rw [baryZero_eq t t0]
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.mpr hs))

/-- L3: the k = 0 case of `main`, in the form used by the reduction skeleton. -/
theorem zero_case (n d : ℕ) (X : Set (HSpace n)) (hX : SmoothProj n d X)
    (c : Chain (2 * 0) (HSpace n)) (hcX : ChainIn X c) (_hcS : IsSmoothChain c) :
    ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n 0 Y ∧
      ∃ a : Chain (2 * 0) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
        ∃ b : Chain (2 * 0 + 1) (HSpace n), ChainIn X b ∧ boundary (2 * 0) b = c - a :=
  zero_case_aux hX.1 c hcX

end ZeroCase

section TopCase

theorem patch_domain_null {n d : ℕ} (U : Set (HChartSpace d))
    (g : HChartSpace d → (Fin (n + 1) → ℂ)) (i : Fin (n + 1)) :
    Measure.addHaar {M : Fin (d + 1) → Fin (n + 1) → ℂ | M (Fin.last d) i = 0 ∧
      (fun a : Fin d => M a.castSucc i) ∈ U ∧ g (fun a : Fin d => M a.castSucc i) i ≠ 0} = 0 := by
  let S : Submodule ℝ (Fin (d + 1) → Fin (n + 1) → ℂ) :=
    { carrier := {M | M (Fin.last d) i = 0}
      zero_mem' := rfl
      add_mem' := by
        intro a b ha hb
        change a _ _ + b _ _ = 0
        rw [ha, hb, add_zero]
      smul_mem' := by
        intro r a ha
        change r • a _ _ = 0
        rw [ha, smul_zero] }
  have hS : S ≠ ⊤ := by
    intro he
    have h1 : (fun _ _ => (1 : ℂ)) ∈ S := by rw [he]; trivial
    exact one_ne_zero (show (1 : ℂ) = 0 from h1)
  exact measure_mono_null (t := (S : Set (Fin (d + 1) → Fin (n + 1) → ℂ))) (fun _ h => h.1)
    (Measure.addHaar_submodule Measure.addHaar S hS)

theorem patch_image_null {n d : ℕ} {U : Set (HChartSpace d)}
    {g : HChartSpace d → (Fin (n + 1) → ℂ)} (hU : IsOpen U)
    (hg : DifferentiableOn ℝ g U) (i : Fin (n + 1)) :
    Measure.addHaar ((fun (M : Fin (d + 1) → Fin (n + 1) → ℂ) (j : Fin (d + 1)) (l : Fin (n + 1)) =>
        if l = i then
          -(∑ b : Fin n, M j (i.succAbove b) * g (fun a : Fin d => M a.castSucc i) (i.succAbove b)) /
            g (fun a : Fin d => M a.castSucc i) i
        else M j l) ''
      {M : Fin (d + 1) → Fin (n + 1) → ℂ | M (Fin.last d) i = 0 ∧
        (fun a : Fin d => M a.castSucc i) ∈ U ∧ g (fun a : Fin d => M a.castSucc i) i ≠ 0}) = 0 := by
  apply addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero Measure.addHaar _
    (patch_domain_null U g i)
  intro M hM
  apply DifferentiableAt.differentiableWithinAt
  have hp : DifferentiableAt ℝ (fun A : Fin (d + 1) → Fin (n + 1) → ℂ =>
      (fun a : Fin d => A a.castSucc i)) M := by fun_prop
  have hlift := ((hg _ hM.2.1).differentiableAt (hU.mem_nhds hM.2.1)).comp M hp
  have hc (t : Fin (n + 1)) : DifferentiableAt ℝ
      (fun A : Fin (d + 1) → Fin (n + 1) → ℂ => g (fun a : Fin d => A a.castSucc i) t) M :=
    differentiableAt_pi.mp hlift t
  apply differentiableAt_pi.mpr
  intro j
  apply differentiableAt_pi.mpr
  intro l
  by_cases h : l = i
  · subst l
    simp only [↓reduceIte, div_eq_mul_inv]
    apply DifferentiableAt.fun_mul _ ((hc i).inv hM.2.2)
    apply DifferentiableAt.neg
    apply DifferentiableAt.fun_sum
    intro b _
    exact DifferentiableAt.mul (by fun_prop) (hc (i.succAbove b))
  · simp only [if_neg h]
    fun_prop

theorem row_in_patch {n d : ℕ} {U : Set (HChartSpace d)}
    {g : HChartSpace d → (Fin (n + 1) → ℂ)} {u : HChartSpace d} (hu : u ∈ U)
    (i : Fin (n + 1)) (hi : g u i ≠ 0) (L : Fin (d + 1) → Fin (n + 1) → ℂ)
    (hL : ∀ j, ∑ l, L j l * g u l = 0) :
    L ∈ (fun (M : Fin (d + 1) → Fin (n + 1) → ℂ) (j : Fin (d + 1)) (l : Fin (n + 1)) =>
        if l = i then
          -(∑ b : Fin n, M j (i.succAbove b) * g (fun a : Fin d => M a.castSucc i) (i.succAbove b)) /
            g (fun a : Fin d => M a.castSucc i) i
        else M j l) ''
      {M : Fin (d + 1) → Fin (n + 1) → ℂ | M (Fin.last d) i = 0 ∧
        (fun a : Fin d => M a.castSucc i) ∈ U ∧ g (fun a : Fin d => M a.castSucc i) i ≠ 0} := by
  let M : Fin (d + 1) → Fin (n + 1) → ℂ := fun j l =>
    if l = i then Fin.lastCases (0 : ℂ) u j else L j l
  have hp : (fun a : Fin d => M a.castSucc i) = u := by
    funext a
    simp [M]
  have hM : ∀ j b, M j (i.succAbove b) = L j (i.succAbove b) := by
    intro j b
    simp [M, Fin.succAbove_ne]
  refine ⟨M, ⟨by simp [M], hp ▸ hu, hp ▸ hi⟩, ?_⟩
  funext j l
  try dsimp only
  by_cases h : l = i
  · subst l
    rw [if_pos rfl, hp]
    simp only [hM]
    rw [div_eq_iff hi]
    have hs := hL j
    rw [Fin.sum_univ_succAbove _ i] at hs
    linear_combination -hs
  · rw [if_neg h]
    simp [M, h]

/-- Port of @Baseball6438's theorem: d+1 generic hyperplanes miss a smooth d-dimensional X. -/
theorem smoothProj_smallSupport {n d : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X) :
    SmallSupport n d X := by
  classical
  obtain ⟨hAlg, _, hCharts⟩ := hX
  choose U V g h hu hv hxV himg hrest using fun x : X => hCharts x x.property
  obtain ⟨T, hT, hcov⟩ := TopologicalSpace.isOpen_iUnion_countable V hv
  let bad : Set (Fin (d + 1) → Fin (n + 1) → ℂ) := ⋃ x ∈ T, ⋃ i : Fin (n + 1),
    (fun (M : Fin (d + 1) → Fin (n + 1) → ℂ) (j : Fin (d + 1)) (l : Fin (n + 1)) =>
        if l = i then
          -(∑ b : Fin n, M j (i.succAbove b) * g x (fun a : Fin d => M a.castSucc i) (i.succAbove b)) /
            g x (fun a : Fin d => M a.castSucc i) i
        else M j l) ''
      {M : Fin (d + 1) → Fin (n + 1) → ℂ | M (Fin.last d) i = 0 ∧
        (fun a : Fin d => M a.castSucc i) ∈ U x ∧ g x (fun a : Fin d => M a.castSucc i) i ≠ 0}
  have hbad : Measure.addHaar bad = 0 := by
    apply (measure_biUnion_null_iff hT).mpr
    intro x _
    apply measure_iUnion_null
    intro i
    exact patch_image_null (hu x).1 ((hu x).2.1.restrictScalars ℝ) i
  have hproper : bad ≠ univ := by
    intro he
    rw [he] at hbad
    exact (NeZero.ne (Measure.addHaar (univ : Set (Fin (d + 1) → Fin (n + 1) → ℂ)))) hbad
  obtain ⟨L, hL⟩ := Set.nonempty_compl.mpr hproper
  refine ⟨hAlg, L, ?_⟩
  intro z hz hzX
  by_contra! hzero
  have hall : projPt z ∈ ⋃ x, V x := mem_iUnion.mpr ⟨⟨_, hzX⟩, hxV ⟨_, hzX⟩⟩
  rw [← hcov] at hall
  obtain ⟨x, hx, hvz⟩ := mem_iUnion₂.mp hall
  obtain ⟨u, huu, he⟩ : ∃ u ∈ U x, projPt (g x u) = projPt z := by
    have hz' : projPt z ∈ X ∩ V x := ⟨hzX, hvz⟩
    rw [← himg x] at hz'
    exact hz'
  have hw := ((hu x).2.2 u huu).1
  obtain ⟨i, hi⟩ : ∃ i, g x u i ≠ 0 := by
    by_contra! ha
    exact hw (funext ha)
  apply hL
  exact mem_iUnion₂.mpr ⟨x, hx, mem_iUnion.mpr ⟨i, row_in_patch huu i hi L
    (fun j => dot_eq_zero_of_projPt_eq hw he.symm (L j) (hzero j))⟩⟩

/-- L4: the k = d case of `main`. -/
theorem top_case (n d : ℕ) (X : Set (HSpace n)) (hX : SmoothProj n d X) (k : ℕ) (hkd : k = d)
    (c : Chain (2 * k) (HSpace n)) (hcX : ChainIn X c) (hcC : IsCycle c) :
    ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧
      ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
        ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a := by
  subst hkd
  exact ⟨X, Set.Subset.rfl, smoothProj_smallSupport hX, c, hcX, hcC, 0, chainIn_zero' X,
    by rw [map_zero, sub_self]⟩

end TopCase


theorem trivial_support {n d : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X) (m : ℕ)
    (c : Chain m (HSpace n)) (hcX : ChainIn X c) (hcC : IsCycle c) :
    ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n d Y ∧
      ∃ a : Chain m (HSpace n), ChainIn Y a ∧ IsCycle a ∧
        ∃ b : Chain (m + 1) (HSpace n), ChainIn X b ∧ boundary m b = c - a := by
  refine ⟨X, Set.Subset.rfl, smoothProj_smallSupport hX, c, hcX, hcC, 0, chainIn_zero' X, ?_⟩
  simp

end OMA.R_wp_hodge_conjecture_R2

-- ===== from H8Chain.lean =====

-- Chain lemmas copied from work/hodge/h3/Chain.lean (h3).
namespace OMA.S_wp_hodge_conjecture
section ChainLemmas
variable {E : Type*} [TopologicalSpace E]

lemma face_face {k : ℕ} (s : Simplex (k + 2) E) (i i' : Fin (k + 3)) (j j' : Fin (k + 2))
    (h : (i.succAbove ∘ j.succAbove) = (i'.succAbove ∘ j'.succAbove)) :
    simplexFace (simplexFace s i) j = simplexFace (simplexFace s i') j' := by
  ext t : 1
  simp only [simplexFace, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  rw [stdSimplex.map_comp_apply, stdSimplex.map_comp_apply]
  simp only [Function.comp_def] at h ⊢
  rw [h]

lemma succAbove_swap {k : ℕ} (i : Fin (k + 3)) (j : Fin (k + 2)) (hij : j.val < i.val) :
    (i.succAbove ∘ j.succAbove) =
      ((⟨j.val, by omega⟩ : Fin (k + 3)).succAbove ∘
        (⟨i.val - 1, by omega⟩ : Fin (k + 2)).succAbove) := by
  funext m
  simp only [Function.comp_apply, Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  apply Fin.ext
  split_ifs <;> simp_all <;> omega

lemma boundary_single (k : ℕ) (s : Simplex (k + 1) E) (q : ℚ) :
    boundary k (Finsupp.single s q) =
      ∑ i : Fin (k + 2), Finsupp.single (simplexFace s i) (q * (-1 : ℚ) ^ i.val) := by
  simp [boundary, Finset.smul_sum, Finsupp.smul_single]

lemma sign_cancel (a b : ℕ) (h : 1 ≤ a) :
    ((-1 : ℚ) ^ a * (-1) ^ b) + ((-1 : ℚ) ^ b * (-1) ^ (a - 1)) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, a = m + 1 := ⟨a - 1, by omega⟩
  simp [pow_succ]; ring

theorem boundary_boundary_single (k : ℕ) (s : Simplex (k + 2) E) :
    boundary k (boundary (k + 1) (Finsupp.single s 1)) = 0 := by
  rw [boundary_single, map_sum]
  simp only [boundary_single, one_mul]
  rw [← Finset.sum_product']
  let g : Fin (k + 3) × Fin (k + 2) → Fin (k + 3) × Fin (k + 2) := fun p =>
    if h : p.2.val < p.1.val then (⟨p.2.val, by omega⟩, ⟨p.1.val - 1, by omega⟩)
    else (⟨p.2.val + 1, by omega⟩, ⟨p.1.val, by omega⟩)
  refine Finset.sum_involution (fun p _ => g p) ?_ ?_ (fun _ _ => Finset.mem_univ _) ?_
  · rintro ⟨i, j⟩ -
    simp only [g]
    split_ifs with h
    · rw [face_face s i _ j _ (succAbove_swap i j h), ← Finsupp.single_add]
      simp only
      rw [sign_cancel i.val j.val (by omega), Finsupp.single_zero]
    · have h' : (⟨j.val, by omega⟩ : Fin (k + 2)).val < (⟨j.val + 1, by omega⟩ : Fin (k + 3)).val := by
        simp
      have e := succAbove_swap (⟨j.val + 1, by omega⟩ : Fin (k + 3)) ⟨i.val, by omega⟩ (by simp; omega)
      have e2 : (⟨(⟨i.val, by omega⟩ : Fin (k + 2)).val, by omega⟩ : Fin (k + 3)) = i := Fin.ext rfl
      have e3 : (⟨(⟨j.val + 1, by omega⟩ : Fin (k + 3)).val - 1, by omega⟩ : Fin (k + 2)) = j :=
        Fin.ext (by simp)
      rw [e2, e3] at e
      rw [face_face s i _ j _ e.symm, ← Finsupp.single_add]
      simp only
      have := sign_cancel (j.val + 1) i.val (by omega)
      simp only [Nat.add_sub_cancel] at this
      rw [show ((-1 : ℚ) ^ i.val * (-1) ^ j.val + (-1) ^ (j.val + 1) * (-1) ^ i.val) = 0 by
        linear_combination this, Finsupp.single_zero]
  · rintro ⟨i, j⟩ - hne heq
    apply hne
    simp only [g] at heq
    split_ifs at heq with h <;> simp [Prod.ext_iff, Fin.ext_iff] at heq <;> omega
  · rintro ⟨i, j⟩ -
    simp only [g]
    by_cases h : j.val < i.val
    · rw [dif_pos h, dif_neg (by simp; omega)]
      ext <;> simp <;> omega
    · rw [dif_neg h, dif_pos (by simp; omega)]
      ext <;> simp

theorem boundary_boundary (k : ℕ) (c : Chain (k + 2) E) :
    boundary k (boundary (k + 1) c) = 0 := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single s q =>
    have : Finsupp.single s q = q • Finsupp.single s (1 : ℚ) := by simp
    rw [this, map_smul, map_smul, boundary_boundary_single, smul_zero]


theorem isCycle_boundary {k : ℕ} (b : Chain (k + 1) E) : IsCycle (boundary k b) := by
  cases k with
  | zero => trivial
  | succ j => exact boundary_boundary j b

lemma ChainIn.zero (X : Set E) {k : ℕ} : ChainIn X (0 : Chain k E) := by
  intro s hs; simp at hs

lemma ChainIn.add {X : Set E} {k : ℕ} {a b : Chain k E} (ha : ChainIn X a) (hb : ChainIn X b) :
    ChainIn X (a + b) := by
  intro s hs
  by_cases h : a s = 0
  · exact hb s (by simpa [h] using hs)
  · exact ha s h

lemma ChainIn.smul {X : Set E} {k : ℕ} {a : Chain k E} (ha : ChainIn X a) (q : ℚ) :
    ChainIn X (q • a) := by
  intro s hs
  exact ha s (by intro h; simp [h] at hs)

lemma ChainIn.neg {X : Set E} {k : ℕ} {a : Chain k E} (ha : ChainIn X a) : ChainIn X (-a) := by
  intro s hs; exact ha s (by simpa using hs)

lemma ChainIn.sub {X : Set E} {k : ℕ} {a b : Chain k E} (ha : ChainIn X a) (hb : ChainIn X b) :
    ChainIn X (a - b) := by
  rw [sub_eq_add_neg]; exact ha.add hb.neg

lemma ChainIn.mono {X Y : Set E} (hXY : X ⊆ Y) {k : ℕ} {a : Chain k E} (ha : ChainIn X a) :
    ChainIn Y a := fun s hs t => hXY (ha s hs t)

lemma ChainIn.single {X : Set E} {k : ℕ} {s : Simplex k E} (hs : ∀ t, s t ∈ X) (q : ℚ) :
    ChainIn X (Finsupp.single s q) := by
  intro s' hs'
  by_cases h : s' = s
  · subst h; exact hs
  · simp [Finsupp.single_apply, Ne.symm h] at hs'

lemma ChainIn.bdry {X : Set E} {k : ℕ} {a : Chain (k + 1) E} (ha : ChainIn X a) :
    ChainIn X (boundary k a) := by
  classical
  have key : ∀ (S : Finset (Simplex (k + 1) E)) (a : Chain (k + 1) E), (∀ s ∈ S, ∀ t, s t ∈ X) →
      ChainIn X (∑ s ∈ S, boundary k (Finsupp.single s (a s))) := by
    intro S a hS
    induction S using Finset.induction_on with
    | empty => simpa using ChainIn.zero X
    | insert x S hx ih =>
      rw [Finset.sum_insert hx]
      refine ChainIn.add ?_ (ih fun s hs => hS s (Finset.mem_insert_of_mem hs))
      rw [boundary_single]
      have hxX := hS x (Finset.mem_insert_self x S)
      refine Finset.sum_induction _ (ChainIn X) (fun _ _ h1 h2 => h1.add h2) (ChainIn.zero X) ?_
      intro i _
      refine ChainIn.single (fun t => ?_) _
      simp only [simplexFace, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
      exact hxX _
  have : boundary k a = ∑ s ∈ a.support, boundary k (Finsupp.single s (a s)) := by
    conv_lhs => rw [← Finsupp.sum_single a]
    rw [Finsupp.sum, map_sum]
  rw [this]
  exact key _ a (fun s hs => ha s (Finsupp.mem_support_iff.mp hs))

/-- `c` and `a` are homologous in `X` in the sense used by `main`. -/
def HomIn (X : Set E) {k : ℕ} (c a : Chain k E) : Prop :=
  ∃ b : Chain (k + 1) E, ChainIn X b ∧ boundary k b = c - a

lemma HomIn.refl (X : Set E) {k : ℕ} (c : Chain k E) : HomIn X c c :=
  ⟨0, ChainIn.zero X, by simp⟩

lemma HomIn.symm {X : Set E} {k : ℕ} {c a : Chain k E} (h : HomIn X c a) : HomIn X a c := by
  obtain ⟨b, hb, e⟩ := h
  exact ⟨-b, hb.neg, by rw [map_neg, e, neg_sub]⟩

lemma HomIn.trans {X : Set E} {k : ℕ} {c a e : Chain k E} (h1 : HomIn X c a) (h2 : HomIn X a e) :
    HomIn X c e := by
  obtain ⟨b1, hb1, e1⟩ := h1
  obtain ⟨b2, hb2, e2⟩ := h2
  exact ⟨b1 + b2, hb1.add hb2, by rw [map_add, e1, e2]; abel⟩

/-- Pushforward of chains along a continuous map commutes with `boundary`. -/
noncomputable def pushChain {F : Type*} [TopologicalSpace F] (f : C(E, F)) (k : ℕ) :
    Chain k E →ₗ[ℚ] Chain k F :=
  Finsupp.lmapDomain ℚ ℚ (fun s : Simplex k E => f.comp s)

theorem boundary_pushChain {F : Type*} [TopologicalSpace F] (f : C(E, F)) (k : ℕ)
    (c : Chain (k + 1) E) : boundary k (pushChain f (k + 1) c) = pushChain f k (boundary k c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single s q =>
    simp only [pushChain, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, boundary_single,
      Finsupp.mapDomain_finsetSum]
    rfl

end ChainLemmas
end OMA.S_wp_hodge_conjecture

-- ===== from Point.lean =====

namespace OMA.H8

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2

/-- The exact target of `main` for one fixed `n d X`. -/
def HodgeAt (n d : ℕ) (X : Set (HSpace n)) : Prop :=
    ∀ k : ℕ, k ≤ d →
    ∀ c : Chain (2 * k) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
    (∀ ω : AmbientForm (HSpace n) (2 * k), OffDiagonalTest X d k ω → period ω c = 0) →
    ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n k Y ∧
      ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
        ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn X b ∧ boundary (2 * k) b = c - a

theorem main_iff : MainTarget ↔
    ∀ n d (X : Set (HSpace n)), SmoothProj n d X → HodgeAt n d X := Iff.rfl

theorem smoothProj_point (n : ℕ) {w : Fin (n + 1) → ℂ} (hw : w ≠ 0) :
    SmoothProj n 0 {projPt w} := by
  refine ⟨projAlg_singleton hw, isConnected_singleton, fun x hx => ?_⟩
  refine ⟨Set.univ, Set.univ, fun _ => w, fun _ => 0, ⟨isOpen_univ, differentiableOn_const _,
    fun _ _ => ⟨hw, rfl⟩⟩, isOpen_univ, trivial, ?_, continuousOn_const,
    fun _ _ => Subsingleton.elim _ _, fun _ _ => Function.injective_of_subsingleton _⟩
  rw [Set.inter_univ]
  exact Set.univ_nonempty.image_const _

/-- A point only admits the chart dimension 0. -/
theorem smoothProj_point_dim {n d : ℕ} {p : HSpace n} (h : SmoothProj n d {p}) : d = 0 := by
  obtain ⟨U, V, g, _, ⟨hU, _, _⟩, _, hpV, himg, _, _, hinj⟩ := h.2.2 p rfl
  have hp : p ∈ (fun u => projPt (g u)) '' U := by rw [himg]; exact ⟨rfl, hpV⟩
  obtain ⟨u, hu, -⟩ := hp
  have hconst : ∀ v ∈ U, projPt (g v) = p := by
    intro v hv
    have : projPt (g v) ∈ ({p} : Set (HSpace n)) ∩ V := himg ▸ ⟨v, hv, rfl⟩
    exact this.1
  have hev : (fun t => projPt (g t)) =ᶠ[nhds u] fun _ => p :=
    Filter.eventually_of_mem (hU.mem_nhds hu) hconst
  have hD : fderiv ℝ (fun t => projPt (g t)) u = 0 := by
    rw [hev.fderiv_eq]; exact fderiv_const_apply p
  have := hinj u hu
  rw [hD] at this
  by_contra hd
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
  have h1 : (Pi.single 0 1 : HChartSpace (d' + 1)) = 0 :=
    this (by simp)
  have := congrFun h1 0
  simp at this

theorem hodge_point (n d : ℕ) {w : Fin (n + 1) → ℂ}
    (h : SmoothProj n d {projPt w}) : HodgeAt n d {projPt w} := by
  have hd := smoothProj_point_dim h
  subst hd
  intro k hk c hcX hcS _ _
  obtain rfl : k = 0 := by omega
  exact zero_case n 0 _ h c hcX hcS

end OMA.H8

-- ===== from PN.lean =====

namespace OMA.H8

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2

/-- Complex projective space P^n inside the matrix model. -/
def PN (n : ℕ) : Set (HSpace n) := {x | ∃ z : Fin (n + 1) → ℂ, z ≠ 0 ∧ projPt z = x}

theorem projAlg_PN (n : ℕ) : ProjAlg n (PN n) :=
  ⟨∅, by simp, fun x => by simp [PN]⟩

/-- The coordinate subspace P^k ⊆ P^n: last n - k coordinates vanish. -/
def CoordSub (n k : ℕ) : Set (HSpace n) :=
  {x | ∃ z : Fin (n + 1) → ℂ, z ≠ 0 ∧ projPt z = x ∧ ∀ i : Fin (n + 1), k < i.val → z i = 0}

theorem projAlg_coordSub (n k : ℕ) : ProjAlg n (CoordSub n k) := by
  refine ⟨{f | ∃ i : Fin (n + 1), k < i.val ∧ f = MvPolynomial.X i}, ?_, ?_⟩
  · rintro f ⟨i, -, rfl⟩
    exact ⟨1, MvPolynomial.isHomogeneous_X ℂ i⟩
  · intro x
    constructor
    · rintro ⟨z, hz, rfl, h⟩
      refine ⟨z, hz, rfl, ?_⟩
      rintro f ⟨i, hi, rfl⟩
      simpa using h i hi
    · rintro ⟨z, hz, rfl, h⟩
      exact ⟨z, hz, rfl, fun i hi => by simpa using h _ ⟨i, hi, rfl⟩⟩

theorem smallSupport_coordSub (n k : ℕ) : SmallSupport n k (CoordSub n k) := by
  refine ⟨projAlg_coordSub n k, fun j i => if i.val = j.val then 1 else 0, ?_⟩
  intro z hz hzY
  obtain ⟨w, hw, he, hw0⟩ := hzY
  by_contra! hall
  -- every coordinate of w with index ≤ k vanishes, hence w = 0
  apply hw
  funext i
  by_cases hi : k < i.val
  · exact hw0 i hi
  · have hj := hall ⟨i.val, by omega⟩
    simp only [ite_mul, one_mul, zero_mul, Fin.val_inj, Finset.sum_ite_eq', Finset.mem_univ,
      if_true] at hj
    have h1 := dot_eq_zero_of_projPt_eq hw he.symm (Pi.single i 1) (by simp [Pi.single_apply, hj])
    simpa [Pi.single_apply] using h1

  
theorem coordSub_subset (n k : ℕ) : CoordSub n k ⊆ PN n := fun _ ⟨z, hz, he, _⟩ => ⟨z, hz, he⟩

theorem coordSub_top (n : ℕ) : CoordSub n n = PN n := by
  ext x
  exact ⟨fun h => coordSub_subset n n h, fun ⟨z, hz, he⟩ => ⟨z, hz, he, fun i hi => by omega⟩⟩

theorem smallSupport_PN (n : ℕ) : SmallSupport n n (PN n) :=
  coordSub_top n ▸ smallSupport_coordSub n n

/-- `main` on P^n in degrees 0 and 2n, for any chart dimension d ≥ n. -/
theorem hodge_PN_extreme (n k : ℕ) (hk : k = 0 ∨ k = n)
    (c : Chain (2 * k) (HSpace n)) (hcX : ChainIn (PN n) c) (hcC : IsCycle c) :
    ∃ Y : Set (HSpace n), Y ⊆ PN n ∧ SmallSupport n k Y ∧
      ∃ a : Chain (2 * k) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
        ∃ b : Chain (2 * k + 1) (HSpace n), ChainIn (PN n) b ∧ boundary (2 * k) b = c - a := by
  rcases hk with rfl | rfl
  · exact zero_case_aux (projAlg_PN n) c hcX
  · exact ⟨_, subset_rfl, smallSupport_PN _, c, hcX, hcC, 0, chainIn_zero' _,
      by rw [map_zero, sub_self]⟩

/-- The exact target holds for X = P^1 (chart dimension 1), with no hypothesis used. -/
theorem hodge_P1 : HodgeAt 1 1 (PN 1) := by
  intro k hk c hcX _ hcC _
  exact hodge_PN_extreme 1 k (by omega) c hcX hcC

theorem hodge_P0 : HodgeAt 0 0 (PN 0) := by
  intro k hk c hcX _ hcC _
  exact hodge_PN_extreme 0 k (by omega) c hcX hcC

end OMA.H8

-- ===== from SmoothPN.lean =====

namespace OMA.H8

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2

theorem diff_star_coord {n : ℕ} (a : Fin (n + 1)) :
    Differentiable ℝ (fun x : Fin (n + 1) → ℂ => star (x a)) := by
  have : (fun x : Fin (n + 1) → ℂ => star (x a)) =
      Complex.conjCLE ∘ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℂ) a) := by
    funext x; rfl
  rw [this]
  exact (Complex.conjCLE.differentiable).comp (ContinuousLinearMap.differentiable _)

theorem projPt_differentiableAt {n : ℕ} {v : Fin (n + 1) → ℂ} (hv : v ≠ 0) :
    DifferentiableAt ℝ (projPt (n := n)) v := by
  have hs := diff_star_coord (n := n)
  have hN := normSum_ne_zero' hv
  unfold projPt
  rw [differentiableAt_pi]
  intro ij
  simp only [div_eq_mul_inv]
  apply DifferentiableAt.mul
  · exact (differentiableAt_apply _ _).mul (hs _ _)
  · refine DifferentiableAt.fun_inv
      (?_ : DifferentiableAt ℝ (fun x : Fin (n + 1) → ℂ => ∑ j, x j * star (x j)) v) hN
    apply DifferentiableAt.fun_sum
    intro j _
    exact (differentiableAt_apply _ _).mul (hs _ _)

/-- Standard affine chart of P^n: insert the coordinate 1 at position i. -/
def chartLift {n : ℕ} (i : Fin (n + 1)) (u : HChartSpace n) : Fin (n + 1) → ℂ :=
  Fin.insertNth i (1 : ℂ) u

/-- Inverse chart: x ↦ (x_{a,i} / x_{i,i})_{a ≠ i}. -/
noncomputable def chartInv {n : ℕ} (i : Fin (n + 1)) (x : HSpace n) : HChartSpace n :=
  fun m => x (i.succAbove m, i) / x (i, i)

def chartDom {n : ℕ} (i : Fin (n + 1)) : Set (HSpace n) := {x | x (i, i) ≠ 0}

theorem chartLift_same {n : ℕ} (i : Fin (n + 1)) (u : HChartSpace n) : chartLift i u i = 1 :=
  Fin.insertNth_apply_same _ _ _

theorem chartLift_ne_zero {n : ℕ} (i : Fin (n + 1)) (u : HChartSpace n) : chartLift i u ≠ 0 := by
  intro h
  have := chartLift_same i u
  rw [h] at this
  simp at this

theorem chartLift_differentiable {n : ℕ} (i : Fin (n + 1)) :
    Differentiable ℂ (chartLift (n := n) i) := by
  rw [differentiable_pi]
  intro j
  induction j using Fin.succAboveCases i with
  | x => simp only [chartLift_same]; exact differentiable_const _
  | p m =>
    simp only [chartLift, Fin.insertNth_apply_succAbove]
    exact differentiable_apply m

theorem projPt_apply {n : ℕ} (z : Fin (n + 1) → ℂ) (a b : Fin (n + 1)) :
    projPt z (a, b) = z a * star (z b) / ∑ j, z j * star (z j) := rfl

theorem chartInv_chartLift {n : ℕ} (i : Fin (n + 1)) (u : HChartSpace n) :
    chartInv i (projPt (chartLift i u)) = u := by
  funext m
  have hN := normSum_ne_zero' (chartLift_ne_zero i u)
  simp only [chartInv, projPt_apply, chartLift_same, star_one, mul_one]
  rw [div_div_div_cancel_right₀ hN, div_one]
  simp [chartLift, Fin.insertNth_apply_succAbove]

theorem projPt_diag_ne_zero {n : ℕ} {z : Fin (n + 1) → ℂ} {i : Fin (n + 1)} (hz : z i ≠ 0) :
    projPt z (i, i) ≠ 0 := by
  have hz' : z ≠ 0 := fun h => hz (by simp [h])
  rw [projPt_apply]
  exact div_ne_zero (mul_ne_zero hz (star_ne_zero.mpr hz)) (normSum_ne_zero' hz')

theorem chartLift_mem {n : ℕ} (i : Fin (n + 1)) (u : HChartSpace n) :
    projPt (chartLift i u) ∈ PN n ∩ chartDom i :=
  ⟨⟨_, chartLift_ne_zero i u, rfl⟩,
    projPt_diag_ne_zero (by rw [chartLift_same]; exact one_ne_zero)⟩

theorem chartLift_image {n : ℕ} (i : Fin (n + 1)) :
    (fun u => projPt (chartLift i u)) '' Set.univ = PN n ∩ chartDom i := by
  ext x
  constructor
  · rintro ⟨u, -, rfl⟩; exact chartLift_mem i u
  · rintro ⟨⟨w, hw, rfl⟩, hdiag⟩
    have hwi : w i ≠ 0 := by
      intro h0
      apply hdiag
      show projPt w (i, i) = 0
      rw [projPt_apply, h0, zero_mul, zero_div]
    refine ⟨fun m => w (i.succAbove m) / w i, trivial, ?_⟩
    have : chartLift i (fun m => w (i.succAbove m) / w i) = (w i)⁻¹ • w := by
      funext j
      induction j using Fin.succAboveCases i with
      | x => rw [chartLift_same]; simp [hwi]
      | p m => simp [chartLift, Fin.insertNth_apply_succAbove, div_eq_inv_mul]
    show projPt _ = projPt w
    rw [this, projPt_smul w (inv_ne_zero hwi)]

theorem chartInv_continuousOn {n : ℕ} (i : Fin (n + 1)) :
    ContinuousOn (chartInv (n := n) i) (PN n ∩ chartDom i) := by
  rw [continuousOn_pi]
  intro m
  exact ContinuousOn.div (continuous_apply _).continuousOn (continuous_apply _).continuousOn
    (fun x hx => hx.2)

theorem chartInv_differentiableAt {n : ℕ} (i : Fin (n + 1)) {x : HSpace n}
    (hx : x (i, i) ≠ 0) : DifferentiableAt ℝ (chartInv (n := n) i) x := by
  rw [differentiableAt_pi]
  intro m
  simp only [chartInv, div_eq_mul_inv]
  exact (differentiableAt_apply _ _).mul
    (DifferentiableAt.fun_inv (differentiableAt_apply (𝕜 := ℝ) (i, i) x) hx)

theorem chart_fderiv_injective {n : ℕ} (i : Fin (n + 1)) (u : HChartSpace n) :
    Function.Injective (fderiv ℝ (fun t => projPt (chartLift i t)) u) := by
  have hf : DifferentiableAt ℝ (fun t => projPt (chartLift i t)) u :=
    (projPt_differentiableAt (chartLift_ne_zero i u)).comp u
      ((chartLift_differentiable i u).restrictScalars ℝ)
  have hh : DifferentiableAt ℝ (chartInv i) (projPt (chartLift i u)) :=
    chartInv_differentiableAt i (chartLift_mem i u).2
  have hid : (chartInv i ∘ fun t => projPt (chartLift i t)) = id := by
    funext t; exact chartInv_chartLift i t
  have hcomp := fderiv_comp u hh hf
  rw [hid, fderiv_id] at hcomp
  intro v w hvw
  have := congrArg (fderiv ℝ (chartInv i) (projPt (chartLift i u))) hvw
  rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, ← hcomp] at this
  simpa using this

theorem isConnected_PN (n : ℕ) : IsConnected (PN n) := by
  have hrank : 1 < Module.rank ℝ (Fin (n + 1) → ℂ) := by
    rw [← Module.finrank_eq_rank, Module.finrank_pi_fintype]
    simp only [Complex.finrank_real_complex, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul]
    norm_cast
    omega
  have hc := isConnected_compl_singleton_of_one_lt_rank hrank 0
  have himg : projPt '' ({0}ᶜ : Set (Fin (n + 1) → ℂ)) = PN n := by
    ext x; simp [PN]
  rw [← himg]
  exact hc.image _ (fun v hv => (projPt_differentiableAt hv).continuousAt.continuousWithinAt)

/-- P^n with its standard charts satisfies the statement's smoothness hypothesis. -/
theorem smoothProj_PN (n : ℕ) : SmoothProj n n (PN n) := by
  refine ⟨projAlg_PN n, isConnected_PN n, ?_⟩
  rintro x ⟨z, hz, rfl⟩
  obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra! h; exact hz (funext h)
  refine ⟨Set.univ, chartDom i, chartLift i, chartInv i,
    ⟨isOpen_univ, (chartLift_differentiable i).differentiableOn,
      fun u _ => ⟨chartLift_ne_zero i u, (chartLift_mem i u).1⟩⟩,
    isOpen_ne_fun (continuous_apply _) continuous_const, projPt_diag_ne_zero hi,
    chartLift_image i, chartInv_continuousOn i, fun u _ => chartInv_chartLift i u,
    fun u _ => chart_fderiv_injective i u⟩

end OMA.H8

-- ===== from PNMiddle.lean =====

namespace OMA.H8

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 Set

/-- Homotopy invariance in the statement's chain model (standard, not in Mathlib for this model):
a cycle in Z is homologous inside X to a cycle in Y when a homotopy, continuous on Z × [0,1],
starts at the identity, stays in X and ends in Y. -/
def HomotopyHyp (n : ℕ) : Prop :=
  ∀ (m : ℕ) (Z X Y : Set (HSpace n)) (H : HSpace n × ℝ → HSpace n),
    ContinuousOn H (Z ×ˢ Icc 0 1) → (∀ z ∈ Z, H (z, 0) = z) →
    (∀ z ∈ Z, ∀ t ∈ Icc (0 : ℝ) 1, H (z, t) ∈ X) → (∀ z ∈ Z, H (z, 1) ∈ Y) →
    ∀ c : Chain m (HSpace n), ChainIn Z c → IsCycle c →
    ∃ a : Chain m (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (m + 1) (HSpace n), ChainIn X b ∧ boundary m b = c - a

/-- The linear map z ↦ (L_j · z)_j. -/
def linMap {n k : ℕ} (L : Fin (k + 1) → Fin (n + 1) → ℂ) :
    (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (k + 1) → ℂ) where
  toFun z j := ∑ i, L j i * z i
  map_add' z w := by funext j; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c z := by
    funext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

/-- General position (standard, a measure-zero argument as in R2's smoothProj_smallSupport):
k + 1 linear forms with no common zero on the image of a smooth 2k-chain, k < n. -/
def AvoidHyp (n : ℕ) : Prop :=
  ∀ k : ℕ, k < n → ∀ c : Chain (2 * k) (HSpace n), ChainIn (PN n) c → IsSmoothChain c →
    ∃ L : Fin (k + 1) → Fin (n + 1) → ℂ,
      ∀ s, c s ≠ 0 → ∀ t, ∀ z : Fin (n + 1) → ℂ, z ≠ 0 → projPt z = s t → linMap L z ≠ 0

section Projection

variable {n k : ℕ} (L : Fin (k + 1) → Fin (n + 1) → ℂ)
  (S : (Fin (k + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ))

/-- Matrix of the projection P = S ∘ L. -/
def Pm (a c : Fin (n + 1)) : ℂ := S (linMap L (fun j => if c = j then 1 else 0)) a

theorem P_apply (z : Fin (n + 1) → ℂ) (a : Fin (n + 1)) :
    S (linMap L z) a = ∑ c, Pm L S a c * z c := by
  have h := (S ∘ₗ linMap L).pi_apply_eq_sum_univ z
  rw [LinearMap.comp_apply] at h
  rw [h]
  simp [Pm, Finset.sum_apply, mul_comm]

def Mm (t : ℝ) (a c : Fin (n + 1)) : ℂ :=
  (1 - (t : ℂ)) * (if a = c then 1 else 0) + (t : ℂ) * Pm L S a c

def Mv (t : ℝ) (z : Fin (n + 1) → ℂ) : Fin (n + 1) → ℂ := fun a => ∑ c, Mm L S t a c * z c

theorem Mv_eq (t : ℝ) (z : Fin (n + 1) → ℂ) :
    Mv L S t z = (1 - (t : ℂ)) • z + (t : ℂ) • S (linMap L z) := by
  funext a
  simp only [Mv, Mm, add_mul, Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    P_apply, mul_assoc, ← Finset.mul_sum]
  congr 1
  simp [ite_mul]

variable {L S}

theorem linMap_Mv (hLS : ∀ z, linMap L (S (linMap L z)) = linMap L z) (t : ℝ) (z : Fin (n + 1) → ℂ) :
    linMap L (Mv L S t z) = linMap L z := by
  rw [Mv_eq, map_add, map_smul, map_smul, hLS]
  module

theorem Mv_zero (z : Fin (n + 1) → ℂ) : Mv L S 0 z = z := by
  rw [Mv_eq]; simp

theorem Mv_one (z : Fin (n + 1) → ℂ) : Mv L S 1 z = S (linMap L z) := by
  rw [Mv_eq]; simp

variable (L S)

/-- The projective homotopy in matrix form: x ↦ M x M^* / tr(M x M^*). -/
noncomputable def num (p : HSpace n × ℝ) (a b : Fin (n + 1)) : ℂ :=
  ∑ c, ∑ d, Mm L S p.2 a c * p.1 (c, d) * star (Mm L S p.2 b d)

noncomputable def Hom (p : HSpace n × ℝ) : HSpace n :=
  fun ab => num L S p ab.1 ab.2 / ∑ e, num L S p e e

theorem num_projPt (z : Fin (n + 1) → ℂ) (t : ℝ) (a b : Fin (n + 1)) :
    num L S (projPt z, t) a b =
      Mv L S t z a * star (Mv L S t z b) / ∑ j, z j * star (z j) := by
  simp only [num, Mv, projPt_apply, star_sum, star_mul', Finset.sum_mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  ring

theorem Hom_projPt {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) (t : ℝ) :
    Hom L S (projPt z, t) = projPt (Mv L S t z) := by
  funext ab
  simp only [Hom, num_projPt, ← Finset.sum_div]
  rw [div_div_div_cancel_right₀ (normSum_ne_zero' hz)]
  rfl

theorem den_projPt_ne_zero {z : Fin (n + 1) → ℂ} (hz : z ≠ 0) (t : ℝ) (hM : Mv L S t z ≠ 0) :
    ∑ e, num L S (projPt z, t) e e ≠ 0 := by
  simp only [num_projPt, ← Finset.sum_div]
  exact div_ne_zero (normSum_ne_zero' hM) (normSum_ne_zero' hz)

theorem num_continuous (a b : Fin (n + 1)) : Continuous fun p : HSpace n × ℝ => num L S p a b := by
  unfold num Mm
  fun_prop

end Projection

/-- Points of P^n off the center Λ = {L = 0}. -/
def offCenter {n k : ℕ} (L : Fin (k + 1) → Fin (n + 1) → ℂ) : Set (HSpace n) :=
  {x | ∃ z : Fin (n + 1) → ℂ, z ≠ 0 ∧ projPt z = x ∧ linMap L z ≠ 0}

/-- The image linear subspace P(W), W = range S. -/
def imageSub {n : ℕ} (P : (Fin (n + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ)) : Set (HSpace n) :=
  {x | ∃ z : Fin (n + 1) → ℂ, z ≠ 0 ∧ projPt z = x ∧ P z = z}

/-- For k ≥ n the n + 1 coordinate forms (padded) have no common zero on P^n. -/
theorem smallSupport_PN_ge {n k : ℕ} (hk : n ≤ k) : SmallSupport n k (PN n) := by
  refine ⟨projAlg_PN n, fun j i => if i.val = j.val then 1 else 0, ?_⟩
  intro z hz _
  obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra! h; exact hz (funext h)
  refine ⟨⟨i.val, by omega⟩, ?_⟩
  simp only [ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single i (fun b _ hb => if_neg (fun h => hb (Fin.ext h)))
    (fun h => absurd (Finset.mem_univ i) h), if_pos rfl]
  exact hi

section Conditional

variable {n k : ℕ} {L : Fin (k + 1) → Fin (n + 1) → ℂ}
  {S : (Fin (k + 1) → ℂ) →ₗ[ℂ] (Fin (n + 1) → ℂ)}

theorem projAlg_imageSub : ProjAlg n (imageSub (S ∘ₗ linMap L)) := by
  classical
  refine ⟨{f | ∃ a, f = MvPolynomial.X a - ∑ c, MvPolynomial.C (Pm L S a c) * MvPolynomial.X c},
    ?_, ?_⟩
  · rintro f ⟨a, rfl⟩
    refine ⟨1, (MvPolynomial.isHomogeneous_X ℂ a).sub
      (MvPolynomial.IsHomogeneous.sum _ _ _ fun c _ => MvPolynomial.isHomogeneous_C_mul_X _ _)⟩
  · have key : ∀ z : Fin (n + 1) → ℂ, (∀ f ∈ {f | ∃ a, f = MvPolynomial.X a -
        ∑ c, MvPolynomial.C (Pm L S a c) * MvPolynomial.X c}, MvPolynomial.eval z f = 0) ↔
        (S ∘ₗ linMap L) z = z := by
      intro z
      constructor
      · intro h
        funext a
        have := h _ ⟨a, rfl⟩
        simp only [map_sub, MvPolynomial.eval_X, map_sum, map_mul, MvPolynomial.eval_C] at this
        rw [LinearMap.comp_apply, P_apply]
        linear_combination -this
      · rintro h f ⟨a, rfl⟩
        have := congrFun h a
        rw [LinearMap.comp_apply, P_apply] at this
        simp only [map_sub, MvPolynomial.eval_X, map_sum, map_mul, MvPolynomial.eval_C]
        linear_combination -this
    intro x
    exact exists_congr fun z => and_congr_right fun _ => and_congr_right fun _ => (key z).symm

theorem smallSupport_imageSub :
    SmallSupport n k (imageSub (S ∘ₗ linMap L)) := by
  refine ⟨projAlg_imageSub, L, ?_⟩
  rintro z hz ⟨w, hw, he, hP⟩
  by_contra! hall
  have hLw : linMap L w = 0 := by
    funext j
    exact dot_eq_zero_of_projPt_eq hw he.symm (L j) (hall j)
  apply hw
  rw [← hP, LinearMap.comp_apply, hLw, map_zero]

theorem Mv_ne_zero (hLS : ∀ z, linMap L (S (linMap L z)) = linMap L z) {z : Fin (n + 1) → ℂ}
    (hz : linMap L z ≠ 0) (t : ℝ) : Mv L S t z ≠ 0 := by
  intro h
  apply hz
  rw [← linMap_Mv hLS t z, h, map_zero]

theorem Hom_continuousOn (hLS : ∀ z, linMap L (S (linMap L z)) = linMap L z) :
    ContinuousOn (Hom L S) (offCenter L ×ˢ Icc 0 1) := by
  rw [continuousOn_pi]
  intro ab
  apply ContinuousOn.div (num_continuous L S _ _).continuousOn
    (continuous_finsetSum _ fun e _ => num_continuous L S e e).continuousOn
  rintro ⟨x, t⟩ ⟨⟨z, hz, rfl, hLz⟩, -⟩
  exact den_projPt_ne_zero L S hz t (Mv_ne_zero hLS hLz t)

/-- P^n, middle degrees, from the two standard topological inputs. -/
theorem hodge_PN_of (n d : ℕ) (hH : HomotopyHyp n) (hA : AvoidHyp n) : HodgeAt n d (PN n) := by
  intro k _ c hcX hcS hcC _
  rcases Nat.lt_or_ge k n with hlt | hge
  · obtain ⟨L, havoid⟩ := hA k hlt c hcX hcS
    obtain ⟨S', hS'⟩ := (linMap L).rangeRestrict.exists_rightInverse_of_surjective
      (LinearMap.range_rangeRestrict _)
    obtain ⟨q, hq⟩ := (linMap L).range.subtype.exists_leftInverse_of_injective
      (Submodule.ker_subtype _)
    let S := S' ∘ₗ q
    have hLS : ∀ z, linMap L (S (linMap L z)) = linMap L z := fun z => by
      have h1 : q (linMap L z) = (linMap L).rangeRestrict z := by
        have := congrArg (fun f => f ((linMap L).rangeRestrict z)) hq
        simpa using this
      have h2 := congrArg (fun f => f ((linMap L).rangeRestrict z)) hS'
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at h2
      simp only [S, LinearMap.comp_apply, h1]
      have h3 := congrArg Subtype.val h2
      simpa using h3
    have hZ : ChainIn (offCenter L) c := by
      intro s hs t
      obtain ⟨z, hz, he⟩ := hcX s hs t
      exact ⟨z, hz, he, havoid s hs t z hz he⟩
    obtain ⟨a, haY, haC, b, hbX, hb⟩ := hH (2 * k) (offCenter L) (PN n)
      (imageSub (S ∘ₗ linMap L)) (Hom L S) (Hom_continuousOn hLS)
      (by
        rintro _ ⟨z, hz, rfl, _⟩
        rw [Hom_projPt L S hz, Mv_zero])
      (by
        rintro _ ⟨z, hz, rfl, hLz⟩ t _
        rw [Hom_projPt L S hz]
        exact ⟨_, Mv_ne_zero hLS hLz t, rfl⟩)
      (by
        rintro _ ⟨z, hz, rfl, hLz⟩
        rw [Hom_projPt L S hz]
        refine ⟨_, Mv_ne_zero hLS hLz 1, rfl, ?_⟩
        rw [Mv_one]; show S (linMap L (S (linMap L z))) = S (linMap L z); rw [hLS])
      c hZ hcC
    refine ⟨imageSub (S ∘ₗ linMap L), fun x ⟨z, hz, he, _⟩ => ⟨z, hz, he⟩,
      smallSupport_imageSub, a, haY, haC, b, hbX, hb⟩
  · exact ⟨PN n, subset_rfl, smallSupport_PN_ge hge, c, hcX, hcC, 0, chainIn_zero' _,
      by rw [map_zero, sub_self]⟩

end Conditional

end OMA.H8

-- ===== from Avoid.lean =====

namespace OMA.H8

open OMA.S_wp_hodge_conjecture OMA.R_wp_hodge_conjecture_R2 Set MeasureTheory

section Avoid

variable {n k : ℕ}

/-- Read 2k real parameters off column i, rows 0..k-1 (real parts, then imaginary parts). -/
def extr (i : Fin (n + 1)) (M : Fin (k + 1) → Fin (n + 1) → ℂ) : Param (2 * k) :=
  fun r => if h : r.val < k then (M ⟨r.val, by omega⟩ i).re
    else (M ⟨r.val - k, by have := r.isLt; omega⟩ i).im

noncomputable def solveMap (v : Param (2 * k) → Fin (n + 1) → ℂ) (i : Fin (n + 1))
    (M : Fin (k + 1) → Fin (n + 1) → ℂ) : Fin (k + 1) → Fin (n + 1) → ℂ :=
  fun j l => if l = i then
      -(∑ b : Fin n, M j (i.succAbove b) * v (extr i M) (i.succAbove b)) / v (extr i M) i
    else M j l

def solveDom (v : Param (2 * k) → Fin (n + 1) → ℂ) (i : Fin (n + 1)) :
    Set (Fin (k + 1) → Fin (n + 1) → ℂ) :=
  {M | M (Fin.last k) i = 0 ∧ v (extr i M) i ≠ 0}

theorem solveDom_null (v : Param (2 * k) → Fin (n + 1) → ℂ) (i : Fin (n + 1)) :
    Measure.addHaar (solveDom v i) = 0 := by
  let S : Submodule ℝ (Fin (k + 1) → Fin (n + 1) → ℂ) :=
    { carrier := {M | M (Fin.last k) i = 0}
      zero_mem' := rfl
      add_mem' := by
        intro a b ha hb
        change a _ _ + b _ _ = 0
        rw [ha, hb, add_zero]
      smul_mem' := by
        intro r a ha
        change r • a _ _ = 0
        rw [ha, smul_zero] }
  have hS : S ≠ ⊤ := by
    intro he
    have h1 : (fun _ _ => (1 : ℂ)) ∈ S := by rw [he]; trivial
    exact one_ne_zero (show (1 : ℂ) = 0 from h1)
  exact measure_mono_null (t := (S : Set (Fin (k + 1) → Fin (n + 1) → ℂ))) (fun _ h => h.1)
    (Measure.addHaar_submodule Measure.addHaar S hS)

theorem extr_differentiable (i : Fin (n + 1)) :
    Differentiable ℝ (extr (k := k) i) := by
  intro M
  rw [differentiableAt_pi]
  intro r
  unfold extr
  by_cases h : r.val < k
  · simp only [h, dif_pos]
    exact (Complex.reCLM.differentiable.comp (by fun_prop)) M
  · simp only [h, dif_neg, not_false_eq_true]
    exact (Complex.imCLM.differentiable.comp (by fun_prop)) M

theorem solveImage_null {v : Param (2 * k) → Fin (n + 1) → ℂ} (hv : Differentiable ℝ v)
    (i : Fin (n + 1)) : Measure.addHaar (solveMap v i '' solveDom v i) = 0 := by
  apply addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero Measure.addHaar _
    (solveDom_null v i)
  intro M hM
  apply DifferentiableAt.differentiableWithinAt
  have hlift := (hv (extr i M)).comp M (extr_differentiable i M)
  have hc (t : Fin (n + 1)) : DifferentiableAt ℝ (fun A => v (extr i A) t) M :=
    differentiableAt_pi.mp hlift t
  apply differentiableAt_pi.mpr
  intro j
  apply differentiableAt_pi.mpr
  intro l
  unfold solveMap
  by_cases h : l = i
  · subst l
    simp only [↓reduceIte, div_eq_mul_inv]
    apply DifferentiableAt.fun_mul _ ((hc i).inv hM.2)
    apply DifferentiableAt.neg
    apply DifferentiableAt.fun_sum
    intro b _
    exact DifferentiableAt.mul (by fun_prop) (hc (i.succAbove b))
  · simp only [if_neg h]
    fun_prop

theorem mem_solveImage (v : Param (2 * k) → Fin (n + 1) → ℂ) (i : Fin (n + 1)) (p : Param (2 * k))
    (hi : v p i ≠ 0) (L : Fin (k + 1) → Fin (n + 1) → ℂ) (hL : ∀ j, ∑ l, L j l * v p l = 0) :
    L ∈ solveMap v i '' solveDom v i := by
  let M : Fin (k + 1) → Fin (n + 1) → ℂ := fun j l =>
    if l = i then (if h : j.val < k then ((p ⟨j.val, by omega⟩ : ℂ) +
      (p ⟨j.val + k, by omega⟩ : ℂ) * Complex.I) else 0) else L j l
  have hp : extr i M = p := by
    funext r
    unfold extr
    by_cases h : r.val < k
    · simp [M, h]
    · have h2 : r.val - k < k := by have := r.isLt; omega
      simp only [M, h, dif_neg, not_false_eq_true, if_true, h2, dif_pos, Complex.add_im,
        Complex.ofReal_im, Complex.mul_im, Complex.I_re, mul_zero, Complex.I_im, mul_one,
        Complex.ofReal_re, zero_add]
      rw [add_zero]
      congr 1
      exact Fin.ext (by simp only; omega)
  have hM : ∀ j b, M j (i.succAbove b) = L j (i.succAbove b) := by
    intro j b
    simp [M, Fin.succAbove_ne]
  refine ⟨M, ⟨by simp [M], hp ▸ hi⟩, ?_⟩
  funext j l
  unfold solveMap
  by_cases h : l = i
  · subst l
    rw [if_pos rfl, hp]
    simp only [hM]
    rw [div_eq_iff hi]
    have hs := hL j
    rw [Fin.sum_univ_succAbove _ i] at hs
    linear_combination -hs
  · rw [if_neg h]
    simp [M, h]

theorem simplexExtension_spec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {j : ℕ}
    {s : Simplex j E} (h : IsSmoothSimplex s) :
    (∀ r : ℕ, ContDiff ℝ r (simplexExtension s)) ∧
      ∀ t : BarySimplex j, simplexExtension s (fun i => t.val i.succ) = s t := by
  unfold simplexExtension
  rw [dif_pos h]
  exact Classical.choose_spec h

/-- General position for smooth chains: k + 1 linear forms with no common zero on the image of
any smooth 2k-chain in P^n. -/
theorem avoid (n : ℕ) : AvoidHyp n := by
  classical
  intro k _ c hcX hcS
  let v : Simplex (2 * k) (HSpace n) → Fin (n + 1) → Param (2 * k) → Fin (n + 1) → ℂ :=
    fun s i p l => simplexExtension s p (l, i)
  have hv : ∀ s, c s ≠ 0 → ∀ i, Differentiable ℝ (v s i) := by
    intro s hs i
    have hG := ((simplexExtension_spec (hcS s hs)).1 1).differentiable (by norm_num)
    rw [differentiable_pi]
    intro l
    exact (differentiable_pi.mp hG (l, i))
  let bad : Set (Fin (k + 1) → Fin (n + 1) → ℂ) :=
    ⋃ s ∈ c.support, ⋃ i : Fin (n + 1), solveMap (v s i) i '' solveDom (v s i) i
  have hbad : Measure.addHaar bad = 0 := by
    apply (measure_biUnion_null_iff c.support.countable_toSet).mpr
    intro s hs
    apply measure_iUnion_null
    intro i
    exact solveImage_null (hv s (Finsupp.mem_support_iff.mp hs) i) i
  have hproper : bad ≠ univ := by
    intro he
    rw [he] at hbad
    exact (NeZero.ne (Measure.addHaar (univ : Set (Fin (k + 1) → Fin (n + 1) → ℂ)))) hbad
  obtain ⟨L, hL⟩ := Set.nonempty_compl.mpr hproper
  refine ⟨L, fun s hs t z hz he hLz => hL ?_⟩
  let p : Param (2 * k) := fun r => t.val r.succ
  have hG : simplexExtension s p = projPt z := ((simplexExtension_spec (hcS s hs)).2 t).trans he.symm
  obtain ⟨i, hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra! ha
    exact hz (funext ha)
  have hvp : ∀ l, v s i p l = projPt z (l, i) := fun l => by simp only [v, hG]
  refine mem_iUnion₂.mpr ⟨s, Finsupp.mem_support_iff.mpr hs, mem_iUnion.mpr ⟨i,
    mem_solveImage (v s i) i p (by rw [hvp]; exact projPt_diag_ne_zero hi) L ?_⟩⟩
  intro j
  simp only [hvp]
  rw [dot_projPt_col]
  have : ∑ l, L j l * z l = 0 := congrFun hLz j
  rw [this, zero_mul, zero_div]

/-- The exact target for P^n, given only homotopy invariance of the chain model. -/
theorem hodge_PN_of_homotopy (n d : ℕ) (hH : HomotopyHyp n) : HodgeAt n d (PN n) :=
  hodge_PN_of n d hH (avoid n)

end Avoid

end OMA.H8

-- ===== from Prism.lean =====

namespace OMA.H8

section Comb
open Finset

theorem prism_comb {G : Type*} [AddCommGroup G] (m : ℕ) (T U : ℕ → ℕ → G)
    (hA : ∀ i j, j < i → i ≤ m → T i j = -U j (i - 1))
    (hB : ∀ i j, i + 1 < j → j ≤ m + 1 → T i j = -U (j - 1) i)
    (hC : ∀ i, i < m → T i (i + 1) + T (i + 1) (i + 1) = 0) :
    ∑ i ∈ range (m + 1), ∑ j ∈ range (m + 2), T i j + ∑ j ∈ range (m + 1), ∑ i ∈ range m, U j i =
      T 0 0 + T m (m + 1) := by
  have split : ∀ i ∈ range (m + 1), ∑ j ∈ range (m + 2), T i j =
      ∑ j ∈ range i, T i j + (T i i + T i (i + 1)) + ∑ j ∈ Ico (i + 2) (m + 2), T i j := by
    intro i hi
    rw [mem_range] at hi
    rw [← sum_range_add_sum_Ico _ (show i ≤ m + 2 by omega),
      sum_eq_sum_Ico_succ_bot (show i < m + 2 by omega),
      sum_eq_sum_Ico_succ_bot (show i + 1 < m + 2 by omega)]
    abel
  rw [sum_congr rfl split, sum_add_distrib, sum_add_distrib]
  have hlow : ∑ i ∈ range (m + 1), ∑ j ∈ range i, T i j =
      -∑ i ∈ range m, ∑ j ∈ range (i + 1), U j i := by
    rw [sum_range_succ', range_zero, sum_empty, add_zero, ← sum_neg_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hi hj
    rw [hA (i + 1) j (by omega) (by omega)]
    rfl
  have hhigh : ∑ i ∈ range (m + 1), ∑ j ∈ Ico (i + 2) (m + 2), T i j =
      -∑ i ∈ range m, ∑ j ∈ Ico (i + 1) (m + 1), U j i := by
    rw [sum_range_succ, Ico_self, sum_empty, add_zero, ← sum_neg_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [← sum_neg_distrib, ← sum_Ico_add' (fun j => T i j) (i + 1) (m + 1) 1]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_Ico] at hj
    rw [hB i (j + 1) (by omega) (by omega)]
    rfl
  have hmid : ∀ k, k ≤ m → ∑ i ∈ range (k + 1), (T i i + T i (i + 1)) = T 0 0 + T k (k + 1) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      rw [sum_range_succ, ih (by omega)]
      have := hC k (by omega)
      calc T 0 0 + T k (k + 1) + (T (k + 1) (k + 1) + T (k + 1) (k + 1 + 1))
          = T 0 0 + (T k (k + 1) + T (k + 1) (k + 1)) + T (k + 1) (k + 1 + 1) := by abel
        _ = T 0 0 + T (k + 1) (k + 1 + 1) := by rw [this]; abel
  rw [hlow, hhigh, hmid m le_rfl, sum_comm (s := range (m + 1)) (t := range m)]
  have hU : ∀ i ∈ range m, ∑ j ∈ range (m + 1), U j i =
      ∑ j ∈ range (i + 1), U j i + ∑ j ∈ Ico (i + 1) (m + 1), U j i := by
    intro i hi
    rw [mem_range] at hi
    rw [sum_range_add_sum_Ico _ (by omega)]
  rw [sum_congr rfl hU, sum_add_distrib]
  abel

end Comb

open OMA.S_wp_hodge_conjecture Set


section Prism

variable {E : Type*} [TopologicalSpace E] {Z : Set E} (Hc : C(Z × Icc (0 : ℝ) 1, E))

theorem sum_map_apply {p m : ℕ} (f : Fin (p + 1) → Fin (m + 1)) (T : Finset (Fin (m + 1)))
    (t : BarySimplex p) :
    ∑ a ∈ T, (stdSimplex.map f t).val a = ∑ b ∈ Finset.univ.filter (fun b => f b ∈ T), t.val b := by
  classical
  show ∑ a ∈ T, FunOnFinite.linearMap ℝ ℝ f t.val a = _
  simp only [FunOnFinite.linearMap_apply_apply]
  rw [Finset.sum_filter, ← Finset.sum_fiberwise Finset.univ f (fun b => if f b ∈ T then t.val b else 0)]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ T)]
  rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
  have h2 : ∑ a ∈ Finset.univ.filter (fun a => a ∉ T),
      ∑ b ∈ Finset.univ.filter (fun b => f b = a), (if f b ∈ T then t.val b else 0) = 0 := by
    refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    rw [if_neg (hb ▸ ha)]
  rw [h2, add_zero]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
  rw [if_pos (hb ▸ ha)]

/-- The time coordinate Σ_{a ∈ T} t_a ∈ [0,1]. -/
noncomputable def timeOf {p : ℕ} (T : Finset (Fin (p + 1))) (t : BarySimplex p) : Icc (0 : ℝ) 1 :=
  ⟨∑ a ∈ T, t.val a, Finset.sum_nonneg fun a _ => t.2.1 a, by
    calc ∑ a ∈ T, t.val a ≤ ∑ a, t.val a :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun a _ _ => t.2.1 a
      _ = 1 := t.2.2⟩

theorem continuous_timeOf {p : ℕ} (T : Finset (Fin (p + 1))) : Continuous (timeOf T) := by
  apply Continuous.subtype_mk
  exact continuous_finsetSum _ fun a _ => (continuous_apply a).comp continuous_subtype_val

/-- A simplex of the prism: t ↦ H(σ(φ_* t), Σ_{a ∈ T} t_a). -/
noncomputable def PS {m p : ℕ} (σ : C(BarySimplex m, Z)) (φ : Fin (p + 1) → Fin (m + 1))
    (T : Finset (Fin (p + 1))) : Simplex p E :=
  ⟨fun t => Hc (σ (stdSimplex.map φ t), timeOf T t),
    Hc.continuous.comp ((σ.continuous.comp (stdSimplex.continuous_map φ)).prodMk
      (continuous_timeOf T))⟩

theorem PS_congr {m p : ℕ} (σ : C(BarySimplex m, Z)) {φ φ' : Fin (p + 1) → Fin (m + 1)}
    {T T' : Finset (Fin (p + 1))} (hφ : ∀ b, φ b = φ' b) (hT : ∀ b, b ∈ T ↔ b ∈ T') :
    PS Hc σ φ T = PS Hc σ φ' T' := by
  have h1 : φ = φ' := funext hφ
  have h2 : T = T' := Finset.ext hT
  subst h1 h2; rfl

theorem face_PS {m p : ℕ} (σ : C(BarySimplex m, Z)) (φ : Fin (p + 2) → Fin (m + 1))
    (T : Finset (Fin (p + 2))) (j : Fin (p + 2)) :
    simplexFace (PS Hc σ φ T) j =
      PS Hc σ (φ ∘ j.succAbove) (Finset.univ.filter fun b => j.succAbove b ∈ T) := by
  ext t
  simp only [simplexFace, PS, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  congr 2
  · rw [stdSimplex.map_comp_apply]
  · apply Subtype.ext
    simp only [timeOf]
    exact sum_map_apply _ _ _

theorem PS_comp {m m' p : ℕ} (σ : C(BarySimplex m, Z)) (ψ : Fin (m' + 1) → Fin (m + 1))
    (φ : Fin (p + 1) → Fin (m' + 1)) (T : Finset (Fin (p + 1))) :
    PS Hc (σ.comp ⟨stdSimplex.map ψ, stdSimplex.continuous_map ψ⟩) φ T = PS Hc σ (ψ ∘ φ) T := by
  ext t
  simp only [PS, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  rw [stdSimplex.map_comp_apply]

theorem val_succAbove {n : ℕ} (p : Fin (n + 1)) (i : Fin n) :
    (p.succAbove i).val = if i.val < p.val then i.val else i.val + 1 := by
  unfold Fin.succAbove
  split_ifs with h1 h2 h2 <;> simp_all [Fin.lt_def]

theorem val_predAbove {n : ℕ} (p : Fin n) (i : Fin (n + 1)) :
    (p.predAbove i).val = if p.val < i.val then i.val - 1 else i.val := by
  unfold Fin.predAbove
  have e : p.castSucc < i ↔ p.val < i.val := Fin.lt_def
  split_ifs with h1 h2 h2
  · simp
  · exact absurd (e.mp h1) h2
  · exact absurd (e.mpr h2) h1
  · simp

/-- Piece i of the prism over σ: vertices v_0..v_i, w_i..w_m. -/
noncomputable def piece {m : ℕ} (σ : C(BarySimplex m, Z)) (i : Fin (m + 1)) : Simplex (m + 1) E :=
  PS Hc σ i.predAbove (Finset.univ.filter fun a => i.val < a.val)

theorem face_piece_same {m : ℕ} (σ : C(BarySimplex m, Z)) (i : Fin (m + 1)) :
    simplexFace (piece Hc σ i) i.castSucc = PS Hc σ id (Finset.univ.filter fun b => i.val ≤ b.val) := by
  rw [piece, face_PS]
  apply PS_congr
  · intro b; apply Fin.ext
    simp only [Function.comp_apply, id, val_predAbove, val_succAbove, Fin.val_castSucc]
    split_ifs <;> omega
  · intro b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, val_succAbove, Fin.val_castSucc]
    split_ifs <;> omega

theorem face_piece_succ {m : ℕ} (σ : C(BarySimplex m, Z)) (i : Fin (m + 1)) :
    simplexFace (piece Hc σ i) i.succ = PS Hc σ id (Finset.univ.filter fun b => i.val < b.val) := by
  rw [piece, face_PS]
  apply PS_congr
  · intro b; apply Fin.ext
    simp only [Function.comp_apply, id, val_predAbove, val_succAbove, Fin.val_succ]
    split_ifs <;> omega
  · intro b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, val_succAbove, Fin.val_succ]
    split_ifs <;> omega

theorem face_piece_low {m : ℕ} (σ : C(BarySimplex (m + 1), Z)) (i : Fin (m + 2)) (j : Fin (m + 3))
    (i' : Fin (m + 1)) (j' : Fin (m + 2)) (hji : j.val < i.val) (hi' : i'.val + 1 = i.val)
    (hj' : j'.val = j.val) :
    simplexFace (piece Hc σ i) j =
      piece Hc (σ.comp ⟨stdSimplex.map j'.succAbove, stdSimplex.continuous_map _⟩) i' := by
  rw [piece, piece, face_PS, PS_comp]
  apply PS_congr
  · intro b; apply Fin.ext
    simp only [Function.comp_apply, val_predAbove, val_succAbove]
    split_ifs <;> omega
  · intro b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, val_succAbove]
    split_ifs <;> omega

theorem face_piece_high {m : ℕ} (σ : C(BarySimplex (m + 1), Z)) (i : Fin (m + 2)) (j : Fin (m + 3))
    (i' : Fin (m + 1)) (j' : Fin (m + 2)) (hji : i.val + 1 < j.val) (hi' : i'.val = i.val)
    (hj' : j'.val + 1 = j.val) :
    simplexFace (piece Hc σ i) j =
      piece Hc (σ.comp ⟨stdSimplex.map j'.succAbove, stdSimplex.continuous_map _⟩) i' := by
  rw [piece, piece, face_PS, PS_comp]
  apply PS_congr
  · intro b; apply Fin.ext
    simp only [Function.comp_apply, val_predAbove, val_succAbove]
    split_ifs <;> omega
  · intro b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, val_succAbove]
    split_ifs <;> omega

/-- Top of the prism: t ↦ H(σ t, 1). -/
noncomputable def topS {m : ℕ} (σ : C(BarySimplex m, Z)) : Simplex m E :=
  ⟨fun t => Hc (σ t, ⟨1, by norm_num, by norm_num⟩),
    Hc.continuous.comp (σ.continuous.prodMk continuous_const)⟩

theorem PS_id_full {m : ℕ} (σ : C(BarySimplex m, Z)) (T : Finset (Fin (m + 1))) (hT : ∀ b, b ∈ T) :
    PS Hc σ id T = topS Hc σ := by
  ext t
  simp only [PS, topS, ContinuousMap.coe_mk, stdSimplex.map_id_apply]
  congr 2
  apply Subtype.ext
  simp only [timeOf]
  rw [show T = Finset.univ from Finset.eq_univ_of_forall hT]
  exact t.2.2

theorem PS_id_empty {m : ℕ} (σ : C(BarySimplex m, Z)) (T : Finset (Fin (m + 1)))
    (hT : ∀ b, b ∉ T) (h0 : ∀ z : Z, Hc (z, ⟨0, by norm_num, by norm_num⟩) = z) :
    PS Hc σ id T = ⟨fun t => (σ t : E), continuous_subtype_val.comp σ.continuous⟩ := by
  ext t
  simp only [PS, ContinuousMap.coe_mk, stdSimplex.map_id_apply]
  rw [show T = ∅ from Finset.eq_empty_of_forall_notMem hT]
  exact h0 (σ t)

end Prism

section PrismChain

variable {E : Type*} [TopologicalSpace E] {Z : Set E} (Hc : C(Z × Icc (0 : ℝ) 1, E))

def liftZ {m : ℕ} (s : Simplex m E) (h : ∀ t, s t ∈ Z) : C(BarySimplex m, Z) :=
  ⟨fun t => ⟨s t, h t⟩, s.continuous.subtype_mk _⟩

open Classical in
noncomputable def prismOf {m : ℕ} (s : Simplex m E) : Chain (m + 1) E :=
  if h : ∀ t, s t ∈ Z then
    ∑ i : Fin (m + 1), Finsupp.single (piece Hc (liftZ s h) i) ((-1 : ℚ) ^ i.val)
  else 0

open Classical in
noncomputable def topOf {m : ℕ} (s : Simplex m E) : Chain m E :=
  if h : ∀ t, s t ∈ Z then Finsupp.single (topS Hc (liftZ s h)) 1 else 0

noncomputable def prism (m : ℕ) : Chain m E →ₗ[ℚ] Chain (m + 1) E :=
  Finsupp.linearCombination ℚ (prismOf Hc)

noncomputable def topChain (m : ℕ) : Chain m E →ₗ[ℚ] Chain m E :=
  Finsupp.linearCombination ℚ (topOf Hc)

theorem liftZ_face {m : ℕ} (s : Simplex (m + 1) E) (h : ∀ t, s t ∈ Z) (j : Fin (m + 2))
    (h' : ∀ t, simplexFace s j t ∈ Z) :
    liftZ (simplexFace s j) h' =
      (liftZ s h).comp ⟨stdSimplex.map j.succAbove, stdSimplex.continuous_map _⟩ := by
  ext t; rfl

end PrismChain

section PrismIdentity

variable {E : Type*} [TopologicalSpace E] {Z : Set E} (Hc : C(Z × Icc (0 : ℝ) 1, E))

/-- ∂P + P∂ = top - id on one simplex of positive dimension. -/
theorem prism_identity_single {m : ℕ} (s : Simplex (m + 1) E) (h : ∀ t, s t ∈ Z)
    (h0 : ∀ z : Z, Hc (z, ⟨0, by norm_num, by norm_num⟩) = z) :
    boundary (m + 1) (prismOf Hc s) + prism Hc m (boundary m (Finsupp.single s 1)) =
      topOf Hc s - Finsupp.single s 1 := by
  classical
  set σ := liftZ s h with hσ
  let T : ℕ → ℕ → Chain (m + 1) E := fun i j =>
    if hij : i < m + 2 ∧ j < m + 3 then
      Finsupp.single (simplexFace (piece Hc σ ⟨i, hij.1⟩) ⟨j, hij.2⟩) ((-1 : ℚ) ^ i * (-1) ^ j)
    else 0
  let U : ℕ → ℕ → Chain (m + 1) E := fun j i =>
    if hij : j < m + 2 ∧ i < m + 1 then
      Finsupp.single (piece Hc (σ.comp ⟨stdSimplex.map (Fin.succAbove ⟨j, hij.1⟩),
        stdSimplex.continuous_map _⟩) ⟨i, hij.2⟩) ((-1 : ℚ) ^ i * (-1) ^ j)
    else 0
  have hL : boundary (m + 1) (prismOf Hc s) =
      ∑ i ∈ Finset.range (m + 2), ∑ j ∈ Finset.range (m + 3), T i j := by
    rw [prismOf, dif_pos h, map_sum]
    rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ Finset.range (m + 3), T i j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [boundary_single, ← Fin.sum_univ_eq_sum_range (fun j => T i j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [T, dif_pos (And.intro i.isLt j.isLt), Fin.eta]
    rfl
  have hR : prism Hc m (boundary m (Finsupp.single s 1)) =
      ∑ j ∈ Finset.range (m + 2), ∑ i ∈ Finset.range (m + 1), U j i := by
    rw [boundary_single, map_sum]
    rw [← Fin.sum_univ_eq_sum_range (fun j => ∑ i ∈ Finset.range (m + 1), U j i)]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hf : ∀ t, simplexFace s j t ∈ Z := fun t => h _
    rw [prism, Finsupp.linearCombination_single, prismOf, dif_pos hf, liftZ_face s h j hf,
      Finset.smul_sum, ← Fin.sum_univ_eq_sum_range (fun i => U j i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [U, dif_pos (And.intro j.isLt i.isLt), Fin.eta, Finsupp.smul_single, smul_eq_mul]
    congr 1
    ring
  rw [hL, hR, prism_comb (m + 1) T U]
  · -- the two ends
    have e0 : T 0 0 = topOf Hc s := by
      simp only [T, dif_pos (show 0 < m + 2 ∧ 0 < m + 3 by omega), pow_zero, mul_one, topOf,
        dif_pos h]
      have := face_piece_same Hc σ (0 : Fin (m + 2))
      rw [show (⟨0, by omega⟩ : Fin (m + 3)) = Fin.castSucc (0 : Fin (m + 2)) from rfl,
        show (⟨0, by omega⟩ : Fin (m + 2)) = (0 : Fin (m + 2)) from rfl, this,
        PS_id_full Hc σ _ (fun b => by simp)]
    have e1 : T (m + 1) (m + 2) = -Finsupp.single s 1 := by
      simp only [T, dif_pos (show m + 1 < m + 2 ∧ m + 2 < m + 3 by omega)]
      have := face_piece_succ Hc σ (Fin.last (m + 1))
      rw [show (⟨m + 2, by omega⟩ : Fin (m + 3)) = (Fin.last (m + 1)).succ from rfl,
        show (⟨m + 1, by omega⟩ : Fin (m + 2)) = Fin.last (m + 1) from rfl, this,
        PS_id_empty Hc σ _ (fun b => by simpa using Nat.lt_succ_iff.mp b.isLt) h0]
      have hs : (⟨fun t => ((σ t : Z) : E), continuous_subtype_val.comp σ.continuous⟩ :
          Simplex (m + 1) E) = s := by ext t; rfl
      rw [hs, ← Finsupp.single_neg, ← pow_add, Odd.neg_one_pow ⟨m + 1, by ring⟩]
    rw [e0, e1, sub_eq_add_neg]
  · intro i j hji hi
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    simp only [T, U, dif_pos (show i' + 1 < m + 2 ∧ j < m + 3 by omega),
      dif_pos (show j < m + 2 ∧ i' + 1 - 1 < m + 1 by omega)]
    rw [face_piece_low Hc σ _ _ ⟨i' + 1 - 1, by omega⟩ ⟨j, by omega⟩ (by simp; omega)
      (by simp) rfl, ← Finsupp.single_neg]
    congr 1
    simp only [Nat.add_sub_cancel, pow_succ]; ring
  · intro i j hij hj
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    simp only [T, U, dif_pos (show i < m + 2 ∧ j' + 1 < m + 3 by omega),
      dif_pos (show j' + 1 - 1 < m + 2 ∧ i < m + 1 by omega)]
    rw [face_piece_high Hc σ _ _ ⟨i, by omega⟩ ⟨j' + 1 - 1, by omega⟩ (by simp; omega)
      rfl (by simp), ← Finsupp.single_neg]
    congr 1
    simp only [Nat.add_sub_cancel, pow_succ]; ring
  · intro i hi
    simp only [T, dif_pos (show i < m + 2 ∧ i + 1 < m + 3 by omega),
      dif_pos (show i + 1 < m + 2 ∧ i + 1 < m + 3 by omega)]
    have h1 : simplexFace (piece Hc σ ⟨i, by omega⟩) ⟨i + 1, by omega⟩ =
        PS Hc σ id (Finset.univ.filter fun b => i < b.val) := face_piece_succ Hc σ ⟨i, by omega⟩
    have h2 : simplexFace (piece Hc σ ⟨i + 1, by omega⟩) ⟨i + 1, by omega⟩ =
        PS Hc σ id (Finset.univ.filter fun b => i + 1 ≤ b.val) :=
      face_piece_same Hc σ ⟨i + 1, by omega⟩
    rw [h1, h2, PS_congr Hc σ (fun b => rfl) (T' := Finset.univ.filter fun b => i + 1 ≤ b.val)
        (by intro b; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega),
      ← Finsupp.single_add]
    rw [show (-1 : ℚ) ^ i * (-1) ^ (i + 1) + (-1) ^ (i + 1) * (-1) ^ (i + 1) = 0 by
      rw [pow_succ]; ring_nf]
    exact Finsupp.single_zero _

end PrismIdentity

section PrismChainLevel

variable {E : Type*} [TopologicalSpace E] {Z : Set E} (Hc : C(Z × Icc (0 : ℝ) 1, E))

theorem prism_identity_single_zero (s : Simplex 0 E) (h : ∀ t, s t ∈ Z)
    (h0 : ∀ z : Z, Hc (z, ⟨0, by norm_num, by norm_num⟩) = z) :
    boundary 0 (prismOf Hc s) = topOf Hc s - Finsupp.single s 1 := by
  classical
  set σ := liftZ s h
  rw [prismOf, dif_pos h, Fin.sum_univ_one, boundary_single, Fin.sum_univ_two]
  have e0 : simplexFace (piece Hc (liftZ s h) 0) 0 = topS Hc σ := by
    rw [show (0 : Fin 2) = Fin.castSucc (0 : Fin 1) from rfl, face_piece_same]
    exact PS_id_full Hc σ _ (fun b => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _⟩)
  have e1 : simplexFace (piece Hc (liftZ s h) 0) 1 = s := by
    rw [show (1 : Fin 2) = Fin.succ (0 : Fin 1) from rfl, face_piece_succ,
      PS_id_empty Hc σ _ (fun b => by simp) h0]
    ext t; rfl
  rw [e0, e1, topOf, dif_pos h, sub_eq_add_neg, ← Finsupp.single_neg]
  norm_num
  rfl

theorem chainIn_sum {X : Set E} {k : ℕ} {ι : Type*} (S : Finset ι) (f : ι → Chain k E)
    (hf : ∀ i ∈ S, ChainIn X (f i)) : ChainIn X (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ChainIn.zero X
  | insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a S)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem chain_eq_sum {k : ℕ} (c : Chain k E) :
    c = ∑ s ∈ c.support, c s • Finsupp.single s (1 : ℚ) := by
  conv_lhs => rw [← Finsupp.sum_single c]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finsupp.smul_single_one]

theorem linear_vanish {k k' : ℕ} (Φ : Chain k E →ₗ[ℚ] Chain k' E) (c : Chain k E)
    (hc : ChainIn Z c) (hΦ : ∀ s : Simplex k E, (∀ t, s t ∈ Z) → Φ (Finsupp.single s 1) = 0) :
    Φ c = 0 := by
  rw [chain_eq_sum c, map_sum]
  refine Finset.sum_eq_zero fun s hs => ?_
  rw [map_smul, hΦ s (hc s (Finsupp.mem_support_iff.mp hs)), smul_zero]

theorem prism_identity {m : ℕ} (c : Chain (m + 1) E) (hc : ChainIn Z c)
    (h0 : ∀ z : Z, Hc (z, ⟨0, by norm_num, by norm_num⟩) = z) :
    boundary (m + 1) (prism Hc (m + 1) c) + prism Hc m (boundary m c) = topChain Hc (m + 1) c - c := by
  have := linear_vanish (boundary (m + 1) ∘ₗ prism Hc (m + 1) + prism Hc m ∘ₗ boundary m -
    topChain Hc (m + 1) + LinearMap.id) c hc (fun s hs => by
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply,
        prism, topChain, Finsupp.linearCombination_single, one_smul]
      rw [← prism, prism_identity_single Hc s hs h0]
      abel)
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.id_apply] at this
  rw [← sub_eq_zero, ← this]; abel

theorem prism_identity_zero (c : Chain 0 E) (hc : ChainIn Z c)
    (h0 : ∀ z : Z, Hc (z, ⟨0, by norm_num, by norm_num⟩) = z) :
    boundary 0 (prism Hc 0 c) = topChain Hc 0 c - c := by
  have := linear_vanish (boundary 0 ∘ₗ prism Hc 0 - topChain Hc 0 + LinearMap.id) c hc
    (fun s hs => by
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply,
        prism, topChain, Finsupp.linearCombination_single, one_smul]
      rw [prism_identity_single_zero Hc s hs h0]
      abel)
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.id_apply] at this
  rw [← sub_eq_zero, ← this]; abel

theorem chainIn_prism {X : Set E} {m : ℕ} (c : Chain m E) (hX : ∀ p, Hc p ∈ X) :
    ChainIn X (prism Hc m c) := by
  classical
  rw [chain_eq_sum c, map_sum]
  refine chainIn_sum _ _ fun s _ => ?_
  rw [map_smul, prism, Finsupp.linearCombination_single, one_smul]
  refine ChainIn.smul ?_ _
  unfold prismOf
  split_ifs with h
  · exact chainIn_sum _ _ fun i _ => ChainIn.single (fun t => hX _) _
  · exact ChainIn.zero X

theorem chainIn_topChain {Y : Set E} {m : ℕ} (c : Chain m E)
    (hY : ∀ z : Z, Hc (z, ⟨1, by norm_num, by norm_num⟩) ∈ Y) :
    ChainIn Y (topChain Hc m c) := by
  classical
  rw [chain_eq_sum c, map_sum]
  refine chainIn_sum _ _ fun s _ => ?_
  rw [map_smul, topChain, Finsupp.linearCombination_single, one_smul]
  refine ChainIn.smul ?_ _
  unfold topOf
  split_ifs with h
  · exact ChainIn.single (fun t => hY _) _
  · exact ChainIn.zero Y

/-- Homotopy invariance in the statement's chain model, for an arbitrary space. -/
theorem homotopy_invariance {X Y : Set E} (m : ℕ)
    (h0 : ∀ z : Z, Hc (z, ⟨0, by norm_num, by norm_num⟩) = z) (hX : ∀ p, Hc p ∈ X)
    (hY : ∀ z : Z, Hc (z, ⟨1, by norm_num, by norm_num⟩) ∈ Y)
    (c : Chain m E) (hc : ChainIn Z c) (hcC : IsCycle c) :
    ∃ a : Chain m E, ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (m + 1) E, ChainIn X b ∧ boundary m b = c - a := by
  refine ⟨topChain Hc m c, chainIn_topChain Hc c hY, ?_, -prism Hc m c,
    (chainIn_prism Hc c hX).neg, ?_⟩
  · cases m with
    | zero => trivial
    | succ m =>
      show boundary m (topChain Hc (m + 1) c) = 0
      have hid := prism_identity Hc c hc h0
      have hb : boundary m c = 0 := hcC
      rw [hb, map_zero, add_zero] at hid
      rw [show topChain Hc (m + 1) c = boundary (m + 1) (prism Hc (m + 1) c) + c by
        rw [hid]; abel, map_add, boundary_boundary, hb, add_zero]
  · rw [map_neg]
    cases m with
    | zero => rw [prism_identity_zero Hc c hc h0]; abel
    | succ m =>
      have hid := prism_identity Hc c hc h0
      have hb : boundary m c = 0 := hcC
      rw [hb, map_zero, add_zero] at hid
      rw [hid]; abel

end PrismChainLevel

end OMA.H8

-- ===== from Final.lean =====

namespace OMA.H8

open OMA.S_wp_hodge_conjecture Set

theorem homotopyHyp (n : ℕ) : HomotopyHyp n := by
  intro m Z X Y H hH h0 hX hY c hc hcC
  let Hc : C(Z × Icc (0 : ℝ) 1, HSpace n) :=
    ⟨fun p => H (p.1.val, p.2.val), hH.comp_continuous
      (continuous_subtype_val.prodMap continuous_subtype_val) fun p => ⟨p.1.2, p.2.2⟩⟩
  exact homotopy_invariance Hc m (fun z => h0 z.1 z.2) (fun p => hX p.1.1 p.1.2 p.2.1 p.2.2)
    (fun z => hY z.1 z.2) c hc hcC

/-- The exact target of `main` holds for X = P^n, every n, every chart dimension d. -/
theorem hodge_PN (n d : ℕ) : HodgeAt n d (PN n) := hodge_PN_of_homotopy n d (homotopyHyp n)

/-- `main` restricted to the sets P^n: for every n and d, SmoothProj n d (PN n) → HodgeAt. -/
theorem main_on_PN (n d : ℕ) (_ : SmoothProj n d (PN n)) : HodgeAt n d (PN n) := hodge_PN n d

/-- The same, in the form of `main` restricted to X = P^n with its SmoothProj certificate. -/
theorem main_PN (n : ℕ) : SmoothProj n n (PN n) ∧ HodgeAt n n (PN n) :=
  ⟨smoothProj_PN n, hodge_PN n n⟩

end OMA.H8

#print axioms OMA.H8.main_PN
#print axioms OMA.H8.hodge_point
#print axioms OMA.H8.homotopy_invariance
