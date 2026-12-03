import OMAReductions.R_Erdos1083_erdos_1083_R2_H2_R1

-- Step Erdos1083.erdos_1083.R2.H2.R1.H1: hypothesis H1 of reduction Erdos1083.erdos_1083.R2.H2.R1
-- Credit: @AscentSB

namespace OMA.E1083Sparse

theorem root_le {x y : ℝ} {e k : ℕ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hk : k ≠ 0)
    (h : x ^ e ≤ y ^ k) : x ^ ((e : ℝ) / (k : ℝ)) ≤ y := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have hR : (x ^ ((e : ℝ) / (k : ℝ))) ^ k ≤ y ^ k := by
    rw [← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hx, div_mul_cancel₀ _ hk',
      Real.rpow_natCast]
    exact h
  exact (pow_le_pow_iff_left₀ (by positivity) hy hk).mp hR

end OMA.E1083Sparse

open scoped EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos1083_erdos_1083_R2_H2_R1.H1 := by
  intro h d hd
  obtain ⟨K, hK1, hK⟩ := h d hd
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK1
  refine ⟨1 / (K : ℝ), by positivity, fun P hP hnot => ?_⟩
  have hnat : ¬ ∃ (Q : Finset (EuclideanSpace ℝ (Fin d))) (f : EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin (d + 1))), Isometry f ∧ (∀ x ∈ Q, f x ∈ P) ∧ 2 ≤ Q.card ∧
      P.card ^ d ≤ Q.card ^ (d + 1) := by
    rintro ⟨Q, f, hf, hQP, hQ2, hle⟩
    apply hnot
    refine ⟨Q, f, hf, hQP, hQ2, ?_⟩
    apply OMA.E1083Sparse.root_le (by positivity) (by positivity) (Nat.succ_ne_zero d)
    exact_mod_cast hle
  have hmain := hK P hP hnat
  have hroot : (P.card : ℝ) ^ ((2 : ℝ) / ((d + 1 : ℕ) : ℝ)) ≤ (K : ℝ) * distinctDistances P := by
    have := OMA.E1083Sparse.root_le (x := (P.card : ℝ)) (y := (K : ℝ) * distinctDistances P)
      (e := 2) (k := d + 1) (by positivity) (by positivity) (Nat.succ_ne_zero d)
      (by exact_mod_cast hmain)
    simpa using this
  rw [one_div_mul_eq_div, div_le_iff₀ hKpos]
  linarith
