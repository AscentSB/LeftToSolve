import OMAReductions.R_CarmichaelTotient_charmichaelTotient_R1_H4_R1_H2_R1

-- Step CarmichaelTotient.charmichaelTotient.R1.H4.R1.H2.R1.H1: hypothesis H1 of reduction CarmichaelTotient.charmichaelTotient.R1.H4.R1.H2.R1
-- Credit: @AscentSB

theorem OMA.solution : OMA.R_CarmichaelTotient_charmichaelTotient_R1_H4_R1_H2_R1.H1 := by
  intro h n hn h1 h2 h3 h4 h5
  have d12 : 108 * 49 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h1 h2
  have d123 : 108 * 49 * 1849 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d12 h3
  have d1234 : 108 * 49 * 1849 * 361 ∣ n :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d123 h4
  have d : 108 * 49 * 1849 * 361 * 16129 ∣ n :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) d1234 h5
  obtain ⟨k, rfl⟩ := d
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0; simp at hn
    · exact h0
  have e : (108 * 49 * 1849 * 361 * 16129 : ℕ) = 56973301988652 := by norm_num
  rw [e]
  exact h k hk
