import OMAReductions.R_Erdos1083_erdos_1083_R1_H2_R1

-- Step Erdos1083.erdos_1083.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1083.erdos_1083.R1.H2.R1
-- Credit: @AscentSB

open Filter

namespace OMA.E1083Lower

theorem root_bound {n D d m : ℕ} (hd : 1 ≤ d) (hdm : d ≤ m) (hn : 1 ≤ n)
    (h : n ^ (2 * m - d) ≤ D ^ (m * d)) :
    (n : ℝ) ^ ((2 : ℝ) / d - 1 / m) ≤ D := by
  have hm : 1 ≤ m := le_trans hd hdm
  have hmd : m * d ≠ 0 := by positivity
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hcast : (((2 * m - d : ℕ)) : ℝ) = 2 * (m : ℝ) - d := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hexp : ((2 : ℝ) / d - 1 / m) * ((m * d : ℕ) : ℝ) = (((2 * m - d : ℕ)) : ℝ) := by
    rw [hcast]
    have : (d : ℝ) ≠ 0 := by positivity
    have : (m : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
  have hR : ((n : ℝ) ^ ((2 : ℝ) / d - 1 / m)) ^ (m * d) ≤ (D : ℝ) ^ (m * d) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), hexp, Real.rpow_natCast]
    exact_mod_cast h
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) hmd).mp hR

end OMA.E1083Lower

theorem OMA.solution : OMA.R_Erdos1083_erdos_1083_R1_H2_R1.H1 := by
  intro h d hd ε hε
  obtain ⟨k, hk⟩ := exists_nat_ge (1 / ε)
  set m := max d k with hm_def
  have hdm : d ≤ m := le_max_left _ _
  have hkm : k ≤ m := le_max_right _ _
  obtain ⟨N, hN⟩ := h d hd m hdm
  rw [eventually_atTop]
  refine ⟨max N 1, fun n hn => ?_⟩
  have hb := OMA.E1083Lower.root_bound (by omega) hdm (le_of_max_le_right hn)
    (hN n (le_of_max_le_left hn))
  refine le_trans ?_ hb
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
  apply Real.rpow_le_rpow_of_exponent_le hnR
  have hmpos : (0 : ℝ) < m := by
    have : (4 : ℝ) ≤ d := by exact_mod_cast hd
    have : (d : ℝ) ≤ m := by exact_mod_cast hdm
    linarith
  have h1 : 1 / ε ≤ (m : ℝ) := le_trans hk (by exact_mod_cast hkm)
  have h2 : 1 / (m : ℝ) ≤ ε := by
    rw [div_le_iff₀ hmpos]
    rw [div_le_iff₀ hε] at h1
    linarith
  linarith
