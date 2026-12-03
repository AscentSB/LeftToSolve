import FormalConjectures.ErdosProblems.«313»
import Mathlib.Tactic

open Finset

namespace E313

theorem m_eq_prod {m : ℕ} {P : Finset ℕ} (h : (m, P) ∈ Erdos313.erdos313Solutions) :
    m = ∏ p ∈ P, p := by
  obtain ⟨hm, hne, hpr, hsum⟩ := h
  set Q : ℕ := ∏ p ∈ P, p with hQ
  set T : ℕ := ∑ p ∈ P, Q / p with hT
  have hdvd : ∀ p ∈ P, p ∣ Q := fun p hp => Finset.dvd_prod_of_mem _ hp
  have hppos : ∀ p ∈ P, 0 < p := fun p hp => (hpr p hp).pos
  have hQpos : 0 < Q := Finset.prod_pos hppos
  -- Q * S = T in ℚ
  have hQS : (Q : ℚ) * ∑ p ∈ P, (1 : ℚ) / p = T := by
    rw [hT, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Nat.cast_div (hdvd p hp) (by exact_mod_cast (hppos p hp).ne')]
    ring
  have hmQ : (m : ℚ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  -- Q = m * (Q - T)
  have hkey : (Q : ℚ) = m * ((Q : ℚ) - T) := by
    rw [← hQS, hsum]; field_simp; ring
  have hTle : T < Q := by
    have : (T : ℚ) < Q := by
      have h1 : (0 : ℚ) < (Q : ℚ) - T := by
        by_contra hc; push_neg at hc
        have : (Q : ℚ) ≤ 0 := by
          rw [hkey]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hc
        have : (0 : ℚ) < Q := by exact_mod_cast hQpos
        linarith
      linarith
    exact_mod_cast this
  have hkeyN : Q = m * (Q - T) := by
    have : ((Q : ℕ) : ℚ) = ((m * (Q - T) : ℕ) : ℚ) := by
      rw [hkey]; push_cast [Nat.cast_sub hTle.le]; ring
    exact_mod_cast this
  -- Q - T = 1
  have hd1 : Q - T = 1 := by
    by_contra hne1
    have hdpos : Q - T ≠ 0 := by omega
    obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd hne1
    have hrQ : r ∣ Q := hkeyN ▸ Dvd.dvd.mul_left hrd m
    have hrP : r ∈ P := by
      rw [hQ] at hrQ
      obtain ⟨p, hp, hrp⟩ := (Prime.dvd_finset_prod_iff hr.prime _).1 hrQ
      have := (Nat.prime_dvd_prime_iff_eq hr (hpr p hp)).1 hrp
      exact this ▸ hp
    have hrT : r ∣ T := by
      have : r ∣ Q - (Q - T) := Nat.dvd_sub hrQ hrd
      rwa [Nat.sub_sub_self hTle.le] at this
    -- T ≡ Q / r mod r
    have hsplit : T = Q / r + ∑ p ∈ P.erase r, Q / p := by
      rw [hT, ← Finset.add_sum_erase _ _ hrP]
    have hrrest : r ∣ ∑ p ∈ P.erase r, Q / p := by
      refine Finset.dvd_sum fun p hp => ?_
      have hpP := Finset.mem_of_mem_erase hp
      have hpr' := Finset.ne_of_mem_erase hp
      have : Q / p = ∏ q ∈ P.erase p, q := by
        rw [hQ, ← Finset.mul_prod_erase P (fun q => q) hpP, Nat.mul_div_cancel_left _ (hppos p hpP)]
      rw [this]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_erase.2 ⟨fun h => hpr' h.symm, hrP⟩)
    have hrQr : r ∣ Q / r := by
      have := (Nat.dvd_add_right hrrest).1 (by rw [add_comm, ← hsplit]; exact hrT)
      exact this
    have hQr : Q / r = ∏ q ∈ P.erase r, q := by
      rw [hQ, ← Finset.mul_prod_erase P (fun q => q) hrP, Nat.mul_div_cancel_left _ (hppos r hrP)]
    rw [hQr] at hrQr
    obtain ⟨p, hp, hrp⟩ := (Prime.dvd_finset_prod_iff hr.prime _).1 hrQr
    have := (Nat.prime_dvd_prime_iff_eq hr (hpr p (Finset.mem_of_mem_erase hp))).1 hrp
    exact Finset.ne_of_mem_erase hp this.symm
  rw [hd1, mul_one] at hkeyN
  exact hkeyN.symm

theorem P_eq_primeFactors {m : ℕ} {P : Finset ℕ} (h : (m, P) ∈ Erdos313.erdos313Solutions) :
    P = m.primeFactors := by
  rw [m_eq_prod h]
  exact (Nat.primeFactors_prod h.2.2.1).symm

theorem iff_pseudoperfect :
    Erdos313.erdos313Solutions.Infinite ↔ {n | Erdos313.IsPrimaryPseudoperfect n}.Infinite := by
  have himg : Prod.fst '' Erdos313.erdos313Solutions = {n | Erdos313.IsPrimaryPseudoperfect n} := by
    ext n; constructor
    · rintro ⟨⟨m, P⟩, h, rfl⟩; exact ⟨P, h⟩
    · rintro ⟨P, h⟩; exact ⟨(n, P), h, rfl⟩
  have hinj : Set.InjOn Prod.fst Erdos313.erdos313Solutions := by
    rintro ⟨m, P⟩ h ⟨m', P'⟩ h' (hm : m = m')
    subst hm
    rw [P_eq_primeFactors h, P_eq_primeFactors h']
  rw [← himg]
  exact ⟨fun h => h.image hinj, fun h => Set.Infinite.of_image _ h⟩

end E313
