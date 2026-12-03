import OMAReductions.R_Erdos1083_erdos_1083_R3

-- Step Erdos1083.erdos_1083.R3.H1: hypothesis H1 of reduction Erdos1083.erdos_1083.R3
-- Credit: @AscentSB

open Filter

namespace OMA.E1083Bridge

theorem log_bounds {D n d j : ℕ} (hd : 3 ≤ d) (hn : 2 ≤ n) (h1 : 1 ≤ D)
    (h2 : D ^ (d * (j + 1)) ≤ n ^ (2 * (j + 1) + d))
    (h3 : n ^ (2 * (j + 1)) ≤ D ^ (d * (j + 1)) * n ^ d) :
    |2 / (d : ℝ) - Real.log D / Real.log n| ≤ 1 / ((j : ℝ) + 1) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hDR : (1 : ℝ) ≤ D := by exact_mod_cast h1
  have hy : 0 < Real.log n := Real.log_pos (by linarith)
  have hx : 0 ≤ Real.log D := Real.log_nonneg hDR
  have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hDpos : (0 : ℝ) < D := by linarith
  have hnpos : (0 : ℝ) < n := by linarith
  have k1 : ((d * (j + 1) : ℕ) : ℝ) * Real.log D ≤ ((2 * (j + 1) + d : ℕ) : ℝ) * Real.log n := by
    rw [← Real.log_pow, ← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast h2
  have k2 : ((2 * (j + 1) : ℕ) : ℝ) * Real.log n ≤
      ((d * (j + 1) : ℕ) : ℝ) * Real.log D + (d : ℝ) * Real.log n := by
    rw [← Real.log_pow, ← Real.log_pow, ← Real.log_pow, ← Real.log_mul (by positivity) (by positivity)]
    apply Real.log_le_log (by positivity)
    exact_mod_cast h3
  push_cast at k1 k2
  set x := Real.log D
  set y := Real.log n
  have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hd0 : (0 : ℝ) < d := by linarith
  have e : 2 / (d : ℝ) - x / y = (2 * y - d * x) / (d * y) := by
    field_simp
  obtain ⟨t, ht_def⟩ : ∃ t : ℝ, t = 1 / ((j : ℝ) + 1) := ⟨_, rfl⟩
  have ht : t * ((j : ℝ) + 1) = 1 := by rw [ht_def]; field_simp
  rw [← ht_def, e, abs_le]
  constructor
  · rw [le_div_iff₀ (by positivity)]
    have hA : (d * x - 2 * y - t * (d * y)) * ((j : ℝ) + 1) =
        d * (j + 1) * x - (2 * (j + 1) + d) * y := by
      have : t * (d * y) * ((j : ℝ) + 1) = d * y := by
        calc t * (d * y) * ((j : ℝ) + 1) = (t * ((j : ℝ) + 1)) * (d * y) := by ring
          _ = d * y := by rw [ht, one_mul]
      linear_combination -1 * this
    have hB : d * x - 2 * y - t * (d * y) ≤ 0 := by
      by_contra hc
      push Not at hc
      have := mul_pos hc hj
      linarith
    linarith
  · rw [div_le_iff₀ (by positivity)]
    have hA : (2 * y - d * x - t * (d * y)) * ((j : ℝ) + 1) =
        2 * (j + 1) * y - (d * (j + 1) * x + d * y) := by
      have : t * (d * y) * ((j : ℝ) + 1) = d * y := by
        calc t * (d * y) * ((j : ℝ) + 1) = (t * ((j : ℝ) + 1)) * (d * y) := by ring
          _ = d * y := by rw [ht, one_mul]
      linear_combination -1 * this
    have hB : 2 * y - d * x - t * (d * y) ≤ 0 := by
      by_contra hc
      push Not at hc
      have := mul_pos hc hj
      linarith
    linarith

end OMA.E1083Bridge

theorem OMA.solution : OMA.R_Erdos1083_erdos_1083_R3.H1 := by
  intro h d hd
  refine ⟨fun n => 2 / (d : ℝ) - Real.log (minimalDistinctDistances (EuclideanSpace ℝ (Fin d)) n) / Real.log n, ?_, ?_⟩
  · show (fun n : ℕ => 2 / (d : ℝ) - Real.log (minimalDistinctDistances (EuclideanSpace ℝ (Fin d)) n) / Real.log n)
        =o[atTop] (fun _ => (1 : ℝ))
    rw [Asymptotics.isLittleO_one_iff, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := h d hd j
    refine ⟨max N 2, fun n hn => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hN n (le_of_max_le_left hn)
    rw [Real.dist_eq, sub_zero]
    exact lt_of_le_of_lt (OMA.E1083Bridge.log_bounds hd (le_of_max_le_right hn) h1 h2 h3) hj
  · obtain ⟨N, hN⟩ := h d hd 0
    rw [eventually_atTop]
    refine ⟨max N 2, fun n hn => ?_⟩
    obtain ⟨h1, -, -⟩ := hN n (le_of_max_le_left hn)
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
    have hDR : (1 : ℝ) ≤ (minimalDistinctDistances (EuclideanSpace ℝ (Fin d)) n : ℝ) := by exact_mod_cast h1
    have hy : Real.log n ≠ 0 := (Real.log_pos (by linarith)).ne'
    simp only [sub_sub_cancel]
    rw [Real.rpow_def_of_pos (by linarith), mul_div_cancel₀ _ hy, Real.exp_log (by linarith)]
