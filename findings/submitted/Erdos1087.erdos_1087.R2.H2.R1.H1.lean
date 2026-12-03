import OMAReductions.R_Erdos1087_erdos_1087_R2_H2_R1

open scoped Classical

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

theorem OMA.solution : OMA.R_Erdos1087_erdos_1087_R2_H2_R1.H1 := by
  intro h2 ε hε
  obtain ⟨m, _, hm1, hmε⟩ := OMA.exists_inv_le hε 1
  obtain ⟨C, hC1, hC⟩ := h2 m hm1
  have hCpos : (0 : ℝ) < C := by exact_mod_cast hC1
  refine ⟨(C : ℝ) ^ ((m : ℝ)⁻¹), by positivity, fun P => ?_⟩
  by_cases hP : 3 ≤ P.card
  · have hn1 : (1 : ℝ) ≤ P.card := by exact_mod_cast (show 1 ≤ P.card by omega)
    have h := hC P hP
    have hr : (((Finset.filter Erdos1087.HasRepeatedDistance (P.powersetCard 3)).card : ℕ) : ℝ) ^ m
        ≤ (C : ℝ) * (P.card : ℝ) ^ (2 * m + 1) := by
      exact_mod_cast h
    have hroot := OMA.root_le (by omega) (by positivity) hr
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity)] at hroot
    have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
    have hexpeq : (((2 * m + 1 : ℕ) : ℝ)) * (m : ℝ)⁻¹ = 2 + (m : ℝ)⁻¹ := by
      push_cast; field_simp
    rw [hexpeq] at hroot
    have hexp : (P.card : ℝ) ^ (2 + (m : ℝ)⁻¹) ≤ (P.card : ℝ) ^ (2 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    calc _ ≤ (C : ℝ) ^ ((m : ℝ)⁻¹) * (P.card : ℝ) ^ (2 + (m : ℝ)⁻¹) := hroot
      _ ≤ (C : ℝ) ^ ((m : ℝ)⁻¹) * (P.card : ℝ) ^ (2 + ε) := by gcongr
  · have hempty : P.powersetCard 3 = ∅ := Finset.powersetCard_eq_empty.mpr (by omega)
    rw [hempty, Finset.filter_empty, Finset.card_empty, Nat.cast_zero]
    positivity
