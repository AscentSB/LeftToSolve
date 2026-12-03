import OMAReductions.R_ABC_abc_R2

-- Step ABC.abc.R2.H1: hypothesis H1 of reduction ABC.abc.R2
-- Credit: @AscentSB

namespace OMA.ABCR2H1

lemma radical_mul_le (x y : ℕ) (hx : x ≠ 0) (hy : y ≠ 0) :
    ABC.radical (x * y) ≤ ABC.radical x * ABC.radical y := by
  unfold ABC.radical
  rw [Nat.primeFactors_mul hx hy]
  have h := Finset.prod_union_inter (s₁ := x.primeFactors) (s₂ := y.primeFactors) (f := id)
  have hpos : 0 < ∏ p ∈ x.primeFactors ∩ y.primeFactors, id p :=
    Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_inter.1 hp).1).pos)
  calc ∏ p ∈ x.primeFactors ∪ y.primeFactors, id p
      ≤ (∏ p ∈ x.primeFactors ∪ y.primeFactors, id p) *
          ∏ p ∈ x.primeFactors ∩ y.primeFactors, id p := Nat.le_mul_of_pos_right _ hpos
    _ = _ := h

lemma radical_le (x : ℕ) (hx : x ≠ 0) : ABC.radical x ≤ x :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hx) (Nat.prod_primeFactors_dvd x)

lemma sixteen_dvd (a b : ℕ) :
    16 ∣ a ^ 4 * (b * (a + b + a) * ((a + b) ^ 2 + a ^ 2)) * (a + b) ^ 4 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  generalize (a : ZMod 16) = x
  generalize (b : ZMod 16) = y
  revert x y
  decide

end OMA.ABCR2H1

open OMA.ABCR2H1 in
theorem OMA.solution : OMA.R_ABC_abc_R2.H1 := by
  intro a b c ha hb hc hpair habc
  subst habc
  have hac : Nat.Coprime a (a + b) := by
    apply hpair (by simp) (by simp)
    omega
  have hAC : Nat.Coprime (a ^ 4) ((a + b) ^ 4) := Nat.Coprime.pow 4 4 hac
  have hsum : a ^ 4 + b * (a + b + a) * ((a + b) ^ 2 + a ^ 2) = (a + b) ^ 4 := by ring
  have hBpos : 0 < b * (a + b + a) * ((a + b) ^ 2 + a ^ 2) := by positivity
  have hAB : Nat.Coprime (a ^ 4) (b * (a + b + a) * ((a + b) ^ 2 + a ^ 2)) := by
    have := hAC
    rw [← hsum, Nat.add_comm, Nat.coprime_add_self_right] at this
    exact this
  have hBC : Nat.Coprime (b * (a + b + a) * ((a + b) ^ 2 + a ^ 2)) ((a + b) ^ 4) := by
    rw [← hsum, Nat.coprime_add_self_right]
    exact hAB.symm
  refine ⟨a ^ 4, b * (a + b + a) * ((a + b) ^ 2 + a ^ 2), (a + b) ^ 4, by positivity, hBpos,
    by positivity, ?_, hsum, rfl, rfl, sixteen_dvd a b, ?_⟩
  · intro x hx y hy hxy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact hAB
    · exact hAC
    · exact hAB.symm
    · exact absurd rfl hxy
    · exact hBC
    · exact hAC.symm
    · exact hBC.symm
    · exact absurd rfl hxy
  · have hK : (a + b + a) * ((a + b) ^ 2 + a ^ 2) ≠ 0 := by positivity
    have habc : a * b * (a + b) ≠ 0 := by positivity
    have e1 : ABC.radical (a ^ 4 * (b * (a + b + a) * ((a + b) ^ 2 + a ^ 2)) * (a + b) ^ 4) =
        ABC.radical (a * b * (a + b) * ((a + b + a) * ((a + b) ^ 2 + a ^ 2))) := by
      unfold ABC.radical
      congr 1
      have h1 : a ≠ 0 := by omega
      have h2 : b ≠ 0 := by omega
      have h3 : a + b ≠ 0 := by omega
      have h4 : a + b + a ≠ 0 := by omega
      have h5 : (a + b) ^ 2 + a ^ 2 ≠ 0 := by positivity
      ext p
      simp only [Nat.mem_primeFactors]
      constructor
      · rintro ⟨hp, hd, -⟩
        refine ⟨hp, ?_, by positivity⟩
        have : p ∣ (a * b * (a + b) * ((a + b + a) * ((a + b) ^ 2 + a ^ 2))) ^ 4 := by
          refine dvd_trans hd ⟨b ^ 3 * ((a + b + a) * ((a + b) ^ 2 + a ^ 2)) ^ 3, by ring⟩
        exact hp.dvd_of_dvd_pow this
      · rintro ⟨hp, hd, -⟩
        refine ⟨hp, ?_, by positivity⟩
        refine dvd_trans hd ⟨a ^ 3 * (a + b) ^ 3, by ring⟩
    rw [e1]
    calc ABC.radical (a * b * (a + b) * ((a + b + a) * ((a + b) ^ 2 + a ^ 2)))
        ≤ ABC.radical (a * b * (a + b)) * ABC.radical ((a + b + a) * ((a + b) ^ 2 + a ^ 2)) :=
          radical_mul_le _ _ habc hK
      _ ≤ ABC.radical (a * b * (a + b)) * ((a + b + a) * ((a + b) ^ 2 + a ^ 2)) :=
          Nat.mul_le_mul_left _ (radical_le _ hK)
      _ ≤ ABC.radical (a * b * (a + b)) * (4 * (a + b) ^ 3) := by
          apply Nat.mul_le_mul_left
          have h1 : a + b + a ≤ 2 * (a + b) := by omega
          have h2 : (a + b) ^ 2 + a ^ 2 ≤ 2 * (a + b) ^ 2 := by nlinarith
          calc (a + b + a) * ((a + b) ^ 2 + a ^ 2) ≤ (2 * (a + b)) * (2 * (a + b) ^ 2) :=
                Nat.mul_le_mul h1 h2
            _ = 4 * (a + b) ^ 3 := by ring
      _ = 4 * (a + b) ^ 3 * ABC.radical (a * b * (a + b)) := by ring
