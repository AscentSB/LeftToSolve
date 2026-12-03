import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Analysis.Convex.Measure
import Mathlib.RingTheory.Complex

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


/-! ## Audit lemmas (h2) -/

/-- For k = 0 no form passes the test: a + b = 0 forces a = b. -/
theorem offDiagonalTest_zero_false {n d : ℕ} (X : Set (HSpace n))
    (ω : AmbientForm (HSpace n) (2 * 0)) : ¬ OffDiagonalTest X d 0 ω := by
  rintro ⟨-, a, b, hab, hne, -⟩
  omega

theorem convex_stdSimplex (j : ℕ) : Convex ℝ (stdSimplex j) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => ?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have := hx.1 i; have := hy.1 i; positivity
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    nlinarith [hx.2, hy.2]

/-- Every point of the integration simplex comes from a barycentric point. -/
theorem exists_bary (j : ℕ) (u : Param j) (hu : u ∈ stdSimplex j) :
    ∃ t : BarySimplex j, (fun i => t.val i.succ) = u := by
  refine ⟨⟨Fin.cons (1 - ∑ i, u i) u, ?_, ?_⟩, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [Fin.cons_zero]; linarith [hu.2]
    · simp only [Fin.cons_succ]; exact hu.1 i
  · simp [Fin.sum_univ_succ]
  · funext i; simp

/-- Two smooth extensions of the same simplex agree on the integration simplex. -/
theorem extensions_agree {j : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Simplex j E) (g₁ g₂ : Param j → E)
    (h₁ : ∀ t : BarySimplex j, g₁ (fun i => t.val i.succ) = s t)
    (h₂ : ∀ t : BarySimplex j, g₂ (fun i => t.val i.succ) = s t) :
    Set.EqOn g₁ g₂ (stdSimplex j) := by
  intro u hu
  obtain ⟨t, rfl⟩ := exists_bary j u hu
  rw [h₁, h₂]

/-- The period of a smooth simplex does not depend on the chosen smooth extension:
any smooth extension computes it (the frontier of the simplex is Lebesgue-null). -/
theorem simplexPeriod_eq {n j : ℕ} (ω : AmbientForm (HSpace n) j)
    (s : Simplex j (HSpace n)) (g : Param j → HSpace n) (hg : ∀ r : ℕ, ContDiff ℝ r g)
    (hgs : ∀ t : BarySimplex j, g (fun i => t.val i.succ) = s t) :
    simplexPeriod ω s =
      ∫ t in stdSimplex j, ω (g t) (fun i => fderiv ℝ g t (Pi.single i (1 : ℝ))) := by
  have h : IsSmoothSimplex s := ⟨g, hg, hgs⟩
  have hc := Classical.choose_spec h
  set g₀ := Classical.choose h with hg₀
  have hext : simplexExtension s = g₀ := by
    unfold simplexExtension; simp [h, hg₀]
  simp only [simplexPeriod, hext]
  have heq : Set.EqOn g₀ g (stdSimplex j) := extensions_agree s g₀ g hc.2 hgs
  have hnull : volume (frontier (stdSimplex j)) = 0 :=
    (convex_stdSimplex j).addHaar_frontier volume
  have hae : interior (stdSimplex j) =ᵐ[volume] stdSimplex j :=
    interior_ae_eq_of_null_frontier hnull
  rw [← setIntegral_congr_set hae, ← setIntegral_congr_set hae]
  refine setIntegral_congr_fun isOpen_interior.measurableSet (fun u hu => ?_)
  have hev : g₀ =ᶠ[nhds u] g :=
    Filter.eventually_of_mem (isOpen_interior.mem_nhds hu)
      (fun v hv => heq (interior_subset hv))
  simp only [heq (interior_subset hu), hev.fderiv_eq]

/-- A smooth simplex with constant extension (a degenerate simplex) has period zero
in positive degree. -/
theorem simplexPeriod_const {n j : ℕ} (ω : AmbientForm (HSpace n) (j + 1))
    (s : Simplex (j + 1) (HSpace n)) (x : HSpace n) (hs : ∀ t, s t = x) :
    simplexPeriod ω s = 0 := by
  rw [simplexPeriod_eq ω s (fun _ => x) (fun r => contDiff_const) (fun t => (hs t).symm)]
  simp only [fderiv_const_apply, zero_apply]
  have h0 : (fun _ : Fin (j + 1) => (0 : HSpace n)) = 0 := rfl
  simp [h0]


/-- The circle character in OffDiagonalTest determines the type: if a+b = a'+b' and
z^a * conj(z)^b = z^a' * conj(z)^b' on the unit circle, then a = a'. -/
theorem circle_char_inj {a b a' b' : ℕ} (hs : a + b = a' + b')
    (h : ∀ z : ℂ, ‖z‖ = 1 → z ^ a * (star z) ^ b = z ^ a' * (star z) ^ b') : a = a' := by
  have key : ∀ z : ℂ, ‖z‖ = 1 → z ^ (a + b') = z ^ (a' + b) := by
    intro z hz
    have hzz : star z * z = 1 := by
      rw [mul_comm]
      have := Complex.mul_conj z
      rw [Complex.normSq_eq_norm_sq, hz] at this
      simpa using this
    have e := congrArg (fun w => w * (z ^ b * z ^ b')) (h z hz)
    calc z ^ (a + b') = z ^ a * (star z * z) ^ b * z ^ b' := by
          rw [hzz, one_pow, mul_one, pow_add]
      _ = z ^ a * star z ^ b * (z ^ b * z ^ b') := by rw [mul_pow]; ring
      _ = z ^ a' * star z ^ b' * (z ^ b * z ^ b') := e
      _ = z ^ a' * (star z * z) ^ b' * z ^ b := by rw [mul_pow]; ring
      _ = z ^ (a' + b) := by rw [hzz, one_pow, mul_one, pow_add]
  by_contra hne
  wlog hlt : a' < a generalizing a b a' b'
  · exact this hs.symm (fun z hz => (h z hz).symm) (fun z hz => (key z hz).symm)
      (Ne.symm hne) (by omega)
  set m := a + b' - (a' + b) with hm
  have hm0 : 0 < m := by omega
  have hsplit : a + b' = m + (a' + b) := by omega
  set z : ℂ := Complex.exp (((Real.pi / m : ℝ) : ℂ) * Complex.I) with hz
  have hz1 : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hz0 : z ≠ 0 := Complex.exp_ne_zero _
  have hzm : z ^ m = 1 := by
    have := key z hz1
    rw [hsplit, pow_add] at this
    have h2 : z ^ (a' + b) ≠ 0 := pow_ne_zero _ hz0
    exact (mul_eq_right₀ h2).mp this
  have : z ^ m = -1 := by
    rw [hz, ← Complex.exp_nat_mul]
    have : (m : ℂ) * (((Real.pi / m : ℝ) : ℂ) * Complex.I) = Real.pi * Complex.I := by
      have : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
      push_cast; field_simp
    rw [this, Complex.exp_pi_mul_I]
  rw [hzm] at this
  norm_num at this


/-- A real alternating 2-form on ℂ (real dimension 2) scales by det = normSq under
complex rotation. -/
theorem real_alt_rot (g : ℂ [⋀^Fin 2]→ₗ[ℝ] ℝ) (z : ℂ) (v : Fin 2 → ℂ) :
    g (fun j => z * v j) = Complex.normSq z * g v := by
  have hg := g.eq_smul_basis_det Complex.basisOneI
  have hv : (fun j => z * v j) = (Algebra.lmul ℝ ℂ z : ℂ →ₗ[ℝ] ℂ) ∘ v := by
    funext j; simp
  rw [hv, hg]
  simp only [AlternatingMap.smul_apply, Module.Basis.det_comp, smul_eq_mul]
  rw [show LinearMap.det (Algebra.lmul ℝ ℂ z : ℂ →ₗ[ℝ] ℂ) = Algebra.norm ℝ z from rfl,
    Algebra.norm_complex_apply]
  ring

theorem complex_alt_rot (β : ℂ [⋀^Fin 2]→ₗ[ℝ] ℂ) (z : ℂ) (v : Fin 2 → ℂ) :
    β (fun j => z * v j) = (Complex.normSq z : ℂ) * β v := by
  apply Complex.ext
  · have := real_alt_rot (Complex.reLm.compAlternatingMap β) z v
    simpa using this
  · have := real_alt_rot (Complex.imLm.compAlternatingMap β) z v
    simpa using this

/-- Type test with a or b exceeding d, checked for d = 1, k = 1: a real alternating
2-form on a complex line satisfying the circle condition with a + b = 2, a ≠ b
(types (2,0) or (0,2)) vanishes. So such a type is allowed but forces ω|TX = 0. -/
theorem type_exceeding_dim_vanishes (β : ℂ [⋀^Fin 2]→ₗ[ℝ] ℂ) (a b : ℕ)
    (hab : a + b = 2) (hne : a ≠ b)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ∀ v : Fin 2 → ℂ,
      β (fun j => z * v j) = (z ^ a * (star z) ^ b) * β v) : β = 0 := by
  ext v
  have h1 := h Complex.I (by simp) v
  rw [complex_alt_rot] at h1
  have hc : Complex.I ^ a * (star Complex.I) ^ b = -1 := by
    rcases (by omega : (a = 2 ∧ b = 0) ∨ (a = 0 ∧ b = 2)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp
    · simp
  rw [hc, Complex.normSq_I] at h1
  simp only [Complex.ofReal_one, one_mul, neg_one_mul] at h1
  simp only [AlternatingMap.zero_apply]
  have : (2 : ℂ) * β v = 0 := by linear_combination h1
  simpa using this


/-- Constant (non-immersive) holomorphic lifts impose nothing: for k ≥ 1 both clauses
of OffDiagonalTest hold at a constant lift, for every form ω and every exponents a b. -/
theorem constant_lift_trivial {n d k : ℕ} (hk : 1 ≤ k) (ω : AmbientForm (HSpace n) (2 * k))
    (a b : ℕ) (w : Fin (n + 1) → ℂ) (u : HChartSpace d) :
    let f := fun t : HChartSpace d => projPt ((fun _ => w) t)
    let D := fderiv ℝ f u
    (∀ v : Fin (2 * k + 1) → HChartSpace d,
        extDeriv ω (f u) (fun j => D (v j)) = 0) ∧
      ∀ (z : ℂ), ‖z‖ = 1 → ∀ v : Fin (2 * k) → HChartSpace d,
        ω (f u) (fun j => D (z • v j)) = (z ^ a * (star z) ^ b) * ω (f u) (fun j => D (v j)) := by
  intro f D
  have hD : D = 0 := fderiv_const_apply _
  have : Nonempty (Fin (2 * k)) := ⟨⟨0, by omega⟩⟩
  refine ⟨fun v => ?_, fun z _ v => ?_⟩
  · simp only [hD, zero_apply]
    exact (extDeriv ω (f u)).map_zero
  · simp only [hD, zero_apply]
    exact (show ((fun _ => (0 : HSpace n)) : Fin (2 * k) → HSpace n) = 0 from rfl) ▸
      by rw [(ω (f u)).map_zero, mul_zero]

end OMA.S_wp_hodge_conjecture
