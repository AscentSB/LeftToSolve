import OMAReductions.R_Erdos1109_erdos_1109_R1_H2_R1

open Filter Asymptotics

lemma OMA.root_le {x y : ℝ} {m : ℕ} (hm : m ≠ 0) (hx : 0 ≤ x) (h : x ^ m ≤ y) :
    x ≤ y ^ ((m : ℝ)⁻¹) := by
  calc x = (x ^ m) ^ ((m : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hx hm).symm
    _ ≤ y ^ ((m : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) h (by positivity)

lemma OMA.exists_inv_le {ε : ℝ} (hε : 0 < ε) (m₀ : ℕ) :
    ∃ m : ℕ, m₀ ≤ m ∧ 1 ≤ m ∧ (m : ℝ)⁻¹ ≤ ε := by
  refine ⟨max (max m₀ 1) ⌈ε⁻¹⌉₊, by omega, by omega, ?_⟩
  have h1 : ε⁻¹ ≤ (max (max m₀ 1) ⌈ε⁻¹⌉₊ : ℕ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  have hpos : (0 : ℝ) < (max (max m₀ 1) ⌈ε⁻¹⌉₊ : ℕ) := by
    have : 1 ≤ max (max m₀ 1) ⌈ε⁻¹⌉₊ := by omega
    exact_mod_cast this
  rw [inv_le_comm₀ hpos hε]
  exact h1

theorem OMA.solution : OMA.R_Erdos1109_erdos_1109_R1_H2_R1.H1 := by
  intro h2 ε hε _
  obtain ⟨m, hm2, hm1, hmε⟩ := OMA.exists_inv_le hε 2
  obtain ⟨C, N₀, _, hC⟩ := h2 m hm2
  refine IsBigO.of_bound ((C : ℝ) ^ ((m : ℝ)⁻¹)) ?_
  rw [eventually_atTop]
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (le_max_right _ _).trans hN
  have h := hC N ((le_max_left _ _).trans hN)
  have hr : ((Erdos1109.f N : ℕ) : ℝ) ^ m ≤ (C : ℝ) * N := by exact_mod_cast h
  have hroot := OMA.root_le (by omega) (by positivity) hr
  rw [Real.mul_rpow (by positivity) (by positivity)] at hroot
  have hexp : (N : ℝ) ^ ((m : ℝ)⁻¹) ≤ (N : ℝ) ^ ε := Real.rpow_le_rpow_of_exponent_le hN1 hmε
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  calc ((Erdos1109.f N : ℕ) : ℝ) ≤ (C : ℝ) ^ ((m : ℝ)⁻¹) * (N : ℝ) ^ ((m : ℝ)⁻¹) := hroot
    _ ≤ (C : ℝ) ^ ((m : ℝ)⁻¹) * (N : ℝ) ^ ε := by gcongr
