import OMAReductions.R_oeis_a139003_R1

namespace OMA.P_oeis_a139003_R1_H2

theorem bern (n N : ℕ) : n ^ N * (n + N) ≤ n * (n + 1) ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h1 : n ^ N ≤ (n + 1) ^ N := Nat.pow_le_pow_left (by omega) N
    calc n ^ (N + 1) * (n + (N + 1)) = n * (n ^ N * (n + N)) + n * n ^ N := by ring
      _ ≤ n * (n * (n + 1) ^ N) + n * (n + 1) ^ N := by
          gcongr
      _ = n * (n + 1) ^ (N + 1) := by ring

theorem fact_ge (K s : ℕ) (h : K ≤ s) : K ^ (s - K) ≤ s.factorial := by
  have h1 := Nat.factorial_mul_pow_sub_le_factorial h
  have h3 : 1 ≤ K.factorial := Nat.factorial_pos K
  calc K ^ (s - K) ≤ K.factorial * K ^ (s - K) := Nat.le_mul_of_pos_left _ h3
    _ ≤ s.factorial := h1

theorem big_aux (c s : ℕ) (hc1 : 1 ≤ c) (hs : 2 * c ^ 2 ≤ s) : c ^ s ≤ s.factorial := by
  have hK : c ^ 2 ≤ s := by omega
  have h1 := fact_ge (c ^ 2) s hK
  have h2 : c ^ s ≤ c ^ (2 * (s - c ^ 2)) := Nat.pow_le_pow_right hc1 (by omega)
  have h3 : c ^ (2 * (s - c ^ 2)) = (c ^ 2) ^ (s - c ^ 2) := pow_mul c 2 _
  omega

theorem big (n s : ℕ) (hn : 2 ≤ n) (hs : 2 * (n ^ (2 * n)) ^ 2 ≤ s) :
    n ^ (2 * s * n) ≤ s.factorial := by
  have hc1 : 1 ≤ n ^ (2 * n) := Nat.one_le_pow _ _ (by omega)
  have h := big_aux (n ^ (2 * n)) s hc1 hs
  have h3 : n ^ (2 * s * n) = (n ^ (2 * n)) ^ s := by
    rw [← pow_mul]
    congr 1
    ring
  rw [h3]
  exact h

end OMA.P_oeis_a139003_R1_H2

open OMA.P_oeis_a139003_R1_H2 in
theorem OMA.solution : OMA.R_oeis_a139003_R1.H2 := by
  classical
  intro n hn
  refine ⟨2 * (n ^ (2 * n)) ^ 2 + n, ?_⟩
  intro s hs
  have hbig := big n s hn (by omega)
  have hex : ∃ j : ℕ, s.factorial < n ^ (2 ^ j) := by
    refine ⟨s.factorial, ?_⟩
    have a1 := Nat.lt_two_pow_self (n := s.factorial)
    have a2 := Nat.lt_two_pow_self (n := 2 ^ s.factorial)
    have a3 : 2 ^ (2 ^ s.factorial) ≤ n ^ (2 ^ s.factorial) := Nat.pow_le_pow_left hn _
    omega
  set j := Nat.find hex with hjdef
  have hj : s.factorial < n ^ (2 ^ j) := Nat.find_spec hex
  have hj0 : j ≠ 0 := by
    intro h0
    rw [h0] at hj
    have : s ≤ s.factorial := Nat.self_le_factorial s
    simp at hj
    omega
  obtain ⟨i, hi⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hprev : n ^ (2 ^ i) ≤ s.factorial := by
    have := Nat.find_min hex (show i < j by omega)
    omega
  set N := 2 ^ j with hN
  have hsq : n ^ N ≤ (2 * s).factorial := by
    have e : n ^ N = (n ^ (2 ^ i)) ^ 2 := by
      rw [hN, hi, ← pow_mul, pow_succ]
    have d : s.factorial * s.factorial ∣ (s + s).factorial :=
      Nat.factorial_mul_factorial_dvd_factorial_add s s
    have d2 : s.factorial * s.factorial ≤ (2 * s).factorial := by
      rw [two_mul]; exact Nat.le_of_dvd (Nat.factorial_pos _) d
    rw [e, sq]
    exact (Nat.mul_le_mul hprev hprev).trans d2
  have hex2 : ∃ m : ℕ, n ^ N ≤ m.factorial := ⟨2 * s, hsq⟩
  set m : ℕ := Nat.find hex2 with hmdef
  have hm : n ^ N ≤ m.factorial := Nat.find_spec hex2
  have hm2 : m ≤ 2 * s := Nat.find_min' hex2 hsq
  have hsm : s < m := by
    by_contra hc
    have : m.factorial ≤ s.factorial := Nat.factorial_le (by omega)
    omega
  obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hm'f : m'.factorial < n ^ N := by
    have := Nat.find_min hex2 (show m' < m by omega)
    omega
  have hNbig : 2 * s * n ≤ N := by
    by_contra hc
    have : n ^ N ≤ n ^ (2 * s * n) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hb := bern n N
  have hb2 : n * (n ^ N * (1 + 2 * s)) ≤ n * (n + 1) ^ N := by
    calc n * (n ^ N * (1 + 2 * s)) = n ^ N * (n + 2 * s * n) := by ring
      _ ≤ n ^ N * (n + N) := by gcongr
      _ ≤ n * (n + 1) ^ N := hb
  have hb3 : n ^ N * (1 + 2 * s) ≤ (n + 1) ^ N :=
    Nat.le_of_mul_le_mul_left hb2 (by omega)
  refine ⟨m, j, by omega, hm2, hm, ?_⟩
  have hmf : m.factorial = (m' + 1) * m'.factorial := by
    rw [hm', Nat.factorial_succ]
  rw [hmf]
  calc (m' + 1) * m'.factorial < (m' + 1) * n ^ N :=
        Nat.mul_lt_mul_of_pos_left hm'f (by omega)
    _ ≤ (1 + 2 * s) * n ^ N := Nat.mul_le_mul_right _ (by omega)
    _ = n ^ N * (1 + 2 * s) := by ring
    _ ≤ (n + 1) ^ N := hb3
