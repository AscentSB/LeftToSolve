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

/-! ## h3: chain-level lemmas for the statement's own definitions (checked, no sorry) -/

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

#print axioms OMA.S_wp_hodge_conjecture.boundary_boundary
#print axioms OMA.S_wp_hodge_conjecture.ChainIn.bdry
#print axioms OMA.S_wp_hodge_conjecture.boundary_pushChain
#print axioms OMA.S_wp_hodge_conjecture.HomIn.trans
