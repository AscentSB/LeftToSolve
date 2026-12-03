import OMAReductions.R_Erdos126_erdos_126_variants_isLittleO_R1_H2_R1

open Filter

theorem OMA.solution : OMA.R_Erdos126_erdos_126_variants_isLittleO_R1_H2_R1.H1 := by
  intro h ε hε
  obtain ⟨K, hK1, hK⟩ := h (⌈1 / ε⌉₊ + 1) (by omega)
  filter_upwards [eventually_ge_atTop K] with k hk
  obtain ⟨A, hA, hc⟩ := hK k hk
  refine ⟨A, hA, ?_⟩
  set c := (∏ p ∈ A.offDiag, (p.1 + p.2)).primeFactors.card
  set m := ⌈1 / ε⌉₊ + 1
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hcR : (m : ℝ) * k * c ≤ 2 ^ k := by exact_mod_cast hc
  have hm : 1 / ε ≤ (m : ℝ) := by
    have := Nat.le_ceil (1 / ε)
    push_cast [m]; linarith
  have hmε : 1 ≤ ε * m := by
    rw [div_le_iff₀ hε] at hm; linarith
  rw [le_div_iff₀ hk0]
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  calc (c : ℝ) * k ≤ ε * m * (c * k) := by nlinarith [mul_nonneg hc0 hk0.le]
    _ = ε * ((m : ℝ) * k * c) := by ring
    _ ≤ ε * 2 ^ k := by gcongr
