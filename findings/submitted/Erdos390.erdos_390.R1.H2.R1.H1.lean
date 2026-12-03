import OMAReductions.R_Erdos390_erdos_390_R1_H2_R1

open Filter Topology

theorem OMA.solution : OMA.R_Erdos390_erdos_390_R1_H2_R1.H1 := by
  intro h2
  set A : ℕ → ℝ := fun n => ((Erdos390.f n : ℝ) - 2 * (n : ℝ)) * Real.log (n : ℝ) with hA
  set g : ℕ → ℝ := fun n => A n / (n : ℝ) with hg
  have hfun : (fun n : ℕ => ((Erdos390.f n : ℝ) - 2 * n) / ((n : ℝ) / Real.log n)) = g := by
    funext n; simp only [hg, hA]; rw [div_div_eq_mul_div]
  rw [hfun]
  have hcauchy : CauchySeq g := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
    have hmpos : (0 : ℝ) < m := lt_trans (by positivity) hm
    have hm1 : 1 ≤ m := by exact_mod_cast hmpos
    have hεm : 1 < ε * m := by
      rw [div_lt_iff₀ hε] at hm; linarith
    obtain ⟨N, hN2, hN⟩ := h2 m hm1
    refine ⟨N, fun n hn => ?_⟩
    have h := hN N n le_rfl hn
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have heq : g n - g N = -((A N * n - A n * N) / (N * n)) := by
      simp only [hg]; field_simp; ring
    have hD : (m : ℝ) * |A N * n - A n * N| ≤ N * n := by
      simpa [hA] using h
    rw [Real.dist_eq, heq, abs_neg, abs_div, abs_of_pos (by positivity : (0 : ℝ) < N * n),
      div_lt_iff₀ (by positivity)]
    have habs : 0 ≤ |A N * n - A n * N| := abs_nonneg _
    have hε2 := mul_le_mul_of_nonneg_left hD hε.le
    rcases habs.eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · nlinarith
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  exact ⟨L, hL⟩
