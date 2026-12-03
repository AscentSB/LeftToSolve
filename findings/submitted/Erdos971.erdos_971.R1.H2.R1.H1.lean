import OMAReductions.R_Erdos971_erdos_971_R1_H2_R1

open Filter
open scoped Classical

private lemma log_bound {m d t p : ℕ} (hm : 1 ≤ m) (hd : 1 ≤ d)
    (h : (d : ℝ) ^ ((m + 1) * t) < Real.exp ((m * p : ℕ) : ℝ)) :
    (1 + 1 / (m : ℝ)) * t * Real.log d < p := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hlog := Real.log_lt_log (by positivity) h
  rw [Real.log_pow, Real.log_exp] at hlog
  push_cast at hlog
  have : (1 + 1 / (m : ℝ)) * t * Real.log d = ((m : ℝ) + 1) * t * Real.log d / m := by
    field_simp
  rw [this, div_lt_iff₀ hm']
  linarith

theorem OMA.solution : OMA.R_Erdos971_erdos_971_R1_H2_R1.H1 := by
  rintro ⟨m, M, N, hm, hM, h⟩
  refine ⟨m, M, hm, hM, ?_⟩
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1] with d hN hd
  refine (h d hN).trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
  intro a ha
  obtain ⟨ha, hcop, hpr⟩ := Finset.mem_filter.mp ha
  exact Finset.mem_filter.mpr ⟨ha, hcop, fun p hp hpa => log_bound hm hd (hpr p hp hpa)⟩
