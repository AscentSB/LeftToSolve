import OMAReductions.R_Erdos1087_erdos_1087_R1_H2_R1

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

theorem OMA.solution : OMA.R_Erdos1087_erdos_1087_R1_H2_R1.H1 := by
  intro h2 ε hε _
  obtain ⟨m, hm3, hm1, hmε⟩ := OMA.exists_inv_le hε 3
  obtain ⟨C, N₀, _, hC⟩ := h2 m hm3
  refine IsBigO.of_bound ((C : ℝ) ^ ((m : ℝ)⁻¹)) ?_
  rw [eventually_atTop]
  refine ⟨max N₀ 1, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (le_max_right _ _).trans hn
  have h := hC n ((le_max_left _ _).trans hn)
  have hr : ((Erdos1087.f n : ℕ) : ℝ) ^ m ≤ (C : ℝ) * (n : ℝ) ^ (3 * m + 1) := by
    exact_mod_cast h
  have hroot := OMA.root_le (by omega) (by positivity) hr
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
    ← Real.rpow_mul (by positivity)] at hroot
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
  have hexpeq : (((3 * m + 1 : ℕ) : ℝ)) * (m : ℝ)⁻¹ = 3 + (m : ℝ)⁻¹ := by
    push_cast; field_simp
  rw [hexpeq] at hroot
  have hexp : (n : ℝ) ^ (3 + (m : ℝ)⁻¹) ≤ (n : ℝ) ^ (3 + ε) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  calc ((Erdos1087.f n : ℕ) : ℝ) ≤ (C : ℝ) ^ ((m : ℝ)⁻¹) * (n : ℝ) ^ (3 + (m : ℝ)⁻¹) := hroot
    _ ≤ (C : ℝ) ^ ((m : ℝ)⁻¹) * (n : ℝ) ^ (3 + ε) := by gcongr
