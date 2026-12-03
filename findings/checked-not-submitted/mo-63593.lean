import OMAStatements.S_mo_63593

-- Problem: Bounding the discrete l2 norm for polynomials.
-- Upstream: formal-conjectures statements/mo-63593.lean:0 (declaration OMA.S_mo_63593.main)
-- Credit: @AscentSB (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open MeasureTheory Matrix OMA.S_mo_63593

lemma OMA.S_mo_63593.poly_sq {d n : ℕ} (v : Index d n → ℝ) (x : Fin d → ℝ) :
    poly v x ^ 2 = ∑ i, ∑ j, v i * v j * (mon i x * mon j x) := by
  simp only [poly, sq, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma OMA.S_mo_63593.quad {d n : ℕ} (A : Matrix (Index d n) (Index d n) ℝ) (v : Index d n → ℝ) :
    star v ⬝ᵥ (A *ᵥ v) = ∑ i, ∑ j, v i * v j * A i j := by
  simp only [star_trivial, dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma OMA.S_mo_63593.quad_moment {d n : ℕ} (Ω : Set (Fin d → ℝ))
    (hint : ∀ i j : Index d n, IntegrableOn (fun x => mon i x * mon j x) Ω)
    (v : Index d n → ℝ) :
    star v ⬝ᵥ (moment Ω *ᵥ v) = ∫ x in Ω, poly v x ^ 2 := by
  rw [quad]
  simp_rw [poly_sq]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hint i j).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (hint i j).const_mul _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]; rfl

lemma OMA.S_mo_63593.quad_sample {d n : ℕ} (X : Finset (Fin d → ℝ)) (v : Index d n → ℝ) :
    star v ⬝ᵥ (sample X *ᵥ v) = (∑ x ∈ X, poly v x ^ 2) / X.card := by
  rw [quad]
  simp_rw [poly_sq, sample, mul_div_assoc', Finset.mul_sum, Finset.sum_div]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [Finset.sum_comm]

theorem OMA.solution : type_of% @OMA.S_mo_63593.main := by
  intro d n _ Ω _ X _ _ hint C hC
  have herm : (C ^ 2 • moment (n := n) Ω - sample X).IsHermitian := by
    ext i j
    simp [moment, sample, mul_comm]
  have key : ∀ v : Index d n → ℝ, star v ⬝ᵥ ((C ^ 2 • moment (n := n) Ω - sample X) *ᵥ v) =
      C ^ 2 * (∫ x in Ω, poly v x ^ 2) - (∑ x ∈ X, poly v x ^ 2) / X.card := by
    intro v
    rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, quad_moment Ω hint,
      quad_sample, smul_eq_mul]
  rw [posSemidef_iff_dotProduct_mulVec]
  simp only [herm, true_and, key, sub_nonneg]
  refine forall_congr' fun v => ?_
  have h1 : 0 ≤ (∑ x ∈ X, poly v x ^ 2) / X.card := by positivity
  have h2 : 0 ≤ ∫ x in Ω, poly v x ^ 2 := integral_nonneg fun x => sq_nonneg _
  have e : C * Real.sqrt (∫ x in Ω, poly v x ^ 2) = Real.sqrt (C ^ 2 * ∫ x in Ω, poly v x ^ 2) := by
    rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC]
  rw [e, Real.sqrt_le_sqrt_iff (by positivity)]
