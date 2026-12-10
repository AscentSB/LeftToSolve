import OMAReductions.R_Irrational_irrational_e_plus_pi_R1

-- Step Irrational.irrational_e_plus_pi.R1.H1: hypothesis H1 of reduction Irrational.irrational_e_plus_pi.R1
-- Credit: @AscentSB

theorem OMA.solution : OMA.R_Irrational_irrational_e_plus_pi_R1.H1 := by
  intro h
  rintro ⟨r, hr⟩
  obtain ⟨p, q, hpos, hlt⟩ := h r.den
  have hden : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  have hx : (q : ℝ) * (Real.exp 1 + Real.pi) - p =
      ((q * r.num - p * r.den : ℤ) : ℝ) / r.den := by
    rw [← hr, Rat.cast_def]
    push_cast
    field_simp
  rw [hx] at hpos hlt
  have hm : (q * r.num - p * r.den : ℤ) ≠ 0 := by
    intro hm
    rw [hm] at hpos
    simp at hpos
  have h1 : (1 : ℝ) ≤ |((q * r.num - p * r.den : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs hm
  rw [abs_div, abs_of_pos hden] at hlt
  have h2 : (1 : ℝ) / r.den ≤ |((q * r.num - p * r.den : ℤ) : ℝ)| / r.den := by gcongr
  have h3 : ((r.den : ℝ) + 1)⁻¹ < 1 / r.den := by
    rw [one_div]
    exact inv_strictAnti₀ hden (by linarith)
  linarith
