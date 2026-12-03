import OMAReductions.R_EswarathasanLevineConjecture_eswarathasan_levine_harmonic_conjecture_R2_H2_R1

-- Step EswarathasanLevineConjecture.eswarathasan_levine_harmonic_conjecture.R2.H2.R1.H1: hypothesis H1 of reduction EswarathasanLevineConjecture.eswarathasan_levine_harmonic_conjecture.R2.H2.R1
-- Credit: @AscentSB
-- H1 := (∀ p : ℕ, p.Prime → (p % 6 = 1 ∨ p % 6 = 5) → (547 < p ∨ p = 83 ∨ p = 127 ∨ p = 397) →     ∃ k : ℕ, 2 ≤ k ∧ ∀ n ∈ Finset.Ico (p ^ k) (p ^ (k + 1)),       ¬ ((p : ℤ) ∣ (harmonic n).num)) →   (∀ p : ℕ, p.Prime → (547 < p ∨ p = 83 ∨ p = 127 ∨ p = 397) →     ∃ k : ℕ, ∀ n ∈ harmonicNumDivisibleSet p, ¬ (p ^ k ≤ n ∧ n < p ^ (k + 1)))

theorem OMA.solution : OMA.R_EswarathasanLevineConjecture_eswarathasan_levine_harmonic_conjecture_R2_H2_R1.H1 := by
  intro h p hp hrange
  have h2 : ¬ 2 ∣ p := by
    intro hd
    have := (Nat.Prime.eq_one_or_self_of_dvd hp 2 hd)
    omega
  have h3 : ¬ 3 ∣ p := by
    intro hd
    have := (Nat.Prime.eq_one_or_self_of_dvd hp 3 hd)
    omega
  have h6 : p % 6 = 1 ∨ p % 6 = 5 := by omega
  obtain ⟨k, -, hk⟩ := h p hp h6 hrange
  refine ⟨k, fun n hn hlt => ?_⟩
  exact hk n (Finset.mem_Ico.mpr hlt) hn.2

