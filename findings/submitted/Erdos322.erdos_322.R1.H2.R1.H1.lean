import OMAReductions.R_Erdos322_erdos_322_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos322_erdos_322_R1_H2_R1.H1 := by
  intro h2 k hk
  obtain ⟨m, hm, hfreq⟩ := h2 k hk
  refine ⟨(m : ℝ)⁻¹, by positivity, ?_⟩
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨n, hNn, hn⟩ := hfreq (N + 1)
  refine ⟨n, ?_, by omega⟩
  show (n : ℝ) ^ (m : ℝ)⁻¹ < _
  have hcast : (n : ℝ) < ((Erdos322.representationCount k n : ℕ) : ℝ) ^ m := by
    exact_mod_cast hn
  have hm0 : m ≠ 0 := by omega
  calc (n : ℝ) ^ (m : ℝ)⁻¹ < ((((Erdos322.representationCount k n : ℕ) : ℝ) ^ m)) ^ (m : ℝ)⁻¹ :=
        Real.rpow_lt_rpow (by positivity) hcast (by positivity)
    _ = _ := Real.pow_rpow_inv_natCast (by positivity) hm0
