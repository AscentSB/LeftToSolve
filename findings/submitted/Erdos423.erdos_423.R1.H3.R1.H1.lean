import OMAReductions.R_Erdos423_erdos_423_R1_H3_R1

open Filter Topology

theorem OMA.solution : OMA.R_Erdos423_erdos_423_R1_H3_R1.H1 := by
  intro h2 a ha
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have hmpos : (0 : ℝ) < m := lt_trans (by positivity) hm
  have hm1 : 1 ≤ m := by exact_mod_cast hmpos
  have hεm : 1 < ε * m := by
    rw [div_lt_iff₀ hε] at hm; linarith
  obtain ⟨K, hK⟩ := h2 a ha m hm1
  refine ⟨K, fun k hk => ?_⟩
  have h := hK k hk
  have hnat : m * (a (2 ^ k) - 2 ^ k) ≤ 2 ^ k := by
    rw [Nat.mul_sub, Nat.sub_le_iff_le_add]
    rw [add_mul, one_mul] at h
    linarith
  set x : ℝ := ((a (2 ^ k) - 2 ^ k : ℕ) : ℝ) with hx
  have hT : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hmx : (m : ℝ) * x ≤ (2 : ℝ) ^ k := by
    rw [hx]; exact_mod_cast hnat
  have hx0 : 0 ≤ x := by positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), div_lt_iff₀ hT]
  rcases hx0.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · nlinarith
