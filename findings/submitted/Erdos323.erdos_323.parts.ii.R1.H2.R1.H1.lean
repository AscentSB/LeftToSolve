import OMAReductions.R_Erdos323_erdos_323_parts_ii_R1_H2_R1

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos323_erdos_323_parts_ii_R1_H2_R1.H1 := by
  intro h2 k m hm hmk
  obtain ⟨C, X, _, hC⟩ := h2 k m hm hmk
  have hk0 : k ≠ 0 := by omega
  refine IsBigO.of_bound ((C : ℝ) ^ ((k : ℝ)⁻¹)) ?_
  rw [eventually_atTop]
  refine ⟨X, fun x hx => ?_⟩
  have h := hC x hx
  have hr : (x : ℝ) ^ m ≤ (C : ℝ) * ((Erdos323.f k m x : ℕ) : ℝ) ^ k := by exact_mod_cast h
  have hroot : ((x : ℝ) ^ m) ^ ((k : ℝ)⁻¹) ≤ ((C : ℝ) * ((Erdos323.f k m x : ℕ) : ℝ) ^ k) ^ ((k : ℝ)⁻¹) :=
    Real.rpow_le_rpow (by positivity) hr (by positivity)
  rw [Real.mul_rpow (by positivity) (by positivity),
    Real.pow_rpow_inv_natCast (by positivity) hk0, ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity), ← div_eq_mul_inv] at hroot
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  exact hroot
