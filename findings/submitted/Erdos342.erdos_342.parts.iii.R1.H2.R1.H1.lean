import OMAReductions.R_Erdos342_erdos_342_parts_iii_R1_H2_R1

open Filter

theorem OMA.solution : OMA.R_Erdos342_erdos_342_parts_iii_R1_H2_R1.H1 := by
  intro h2 a ha M
  have hmono := (OMA.R_Erdos342_erdos_342_parts_iii_R1.ulam_strictMono ha).monotone
  obtain ⟨K, hK⟩ := h2 a ha (2 * M)
  rw [eventually_atTop]
  refine ⟨2 ^ K, fun n hn => ?_⟩
  have hn0 : n ≠ 0 := by have := Nat.one_le_two_pow (n := K); omega
  set k := Nat.log 2 n with hk
  have hlow : 2 ^ k ≤ n := Nat.pow_log_le_self 2 hn0
  have hupp : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) n
  have hKk : K ≤ k := by
    rw [hk]; exact Nat.le_log_of_pow_le (by decide) hn
  have h1 := hK k hKk
  have h2' : a (2 ^ k) ≤ a n := hmono hlow
  have h3 : M * n ≤ M * 2 ^ (k + 1) := Nat.mul_le_mul_left M hupp.le
  rw [pow_succ] at h3
  nlinarith
