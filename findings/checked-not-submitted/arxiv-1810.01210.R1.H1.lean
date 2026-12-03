import OMAReductions.R_arxiv_1810_01210_R1

namespace OMA.ThueH1

def tm : ℕ → ℕ
  | 0 => 0
  | n + 1 => (tm ((n + 1) / 2) + (n + 1) % 2) % 2
decreasing_by omega

lemma tm_eq (n : ℕ) : tm n = (tm (n / 2) + n % 2) % 2 := by
  cases n with
  | zero => simp [tm]
  | succ n => rw [tm]

lemma tm_le (n : ℕ) : tm n ≤ 1 := by
  rw [tm_eq]; omega

lemma tm_even_ne (m : ℕ) : tm (2 * m) ≠ tm (2 * m + 1) := by
  rw [tm_eq (2 * m), tm_eq (2 * m + 1)]
  have h1 : 2 * m / 2 = m := by omega
  have h2 : (2 * m + 1) / 2 = m := by omega
  rw [h1, h2]
  have := tm_le m
  omega

lemma tm_overlap_free : ∀ L : ℕ, 1 ≤ L → ∀ i : ℕ,
    ¬ ∀ j ≤ L, tm (i + j) = tm (i + L + j) := by
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
  intro hL i h
  rcases Nat.even_or_odd L with ⟨M, hM⟩ | ⟨M, hM⟩
  · -- L = M + M
    have hM1 : 1 ≤ M := by omega
    apply ih M (by omega) hM1 (i / 2)
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0
      have h0 := h 0 (by omega)
      rw [tm_eq (i + 0), tm_eq (i + L + 0)] at h0
      have e1 : (i + 0) / 2 = i / 2 := by omega
      have e2 : (i + L + 0) / 2 = i / 2 + M := by omega
      have e3 : (i + L + 0) % 2 = (i + 0) % 2 := by omega
      rw [e1, e2, e3] at h0
      have := tm_le (i / 2)
      have := tm_le (i / 2 + M)
      simp only [add_zero]
      omega
    · have hj := h (2 * (i / 2 + k) - i) (by omega)
      have e0 : i + (2 * (i / 2 + k) - i) = 2 * (i / 2 + k) := by omega
      have e0' : i + L + (2 * (i / 2 + k) - i) = 2 * (i / 2 + k + M) := by omega
      rw [e0, e0', tm_eq (2 * (i / 2 + k)), tm_eq (2 * (i / 2 + k + M))] at hj
      have e1 : 2 * (i / 2 + k) / 2 = i / 2 + k := by omega
      have e2 : 2 * (i / 2 + k + M) / 2 = i / 2 + M + k := by omega
      have e3 : 2 * (i / 2 + k + M) % 2 = 0 := by omega
      have e4 : 2 * (i / 2 + k) % 2 = 0 := by omega
      rw [e1, e2, e3, e4] at hj
      have := tm_le (i / 2 + k)
      have := tm_le (i / 2 + M + k)
      omega
  · -- L odd: consecutive terms differ on [i, i+L]
    have step : ∀ j < L, tm (i + j) ≠ tm (i + j + 1) := by
      intro j hj
      rcases Nat.even_or_odd (i + j) with ⟨q, hq⟩ | ⟨q, hq⟩
      · have := tm_even_ne q
        rw [show i + j = 2 * q by omega]
        exact this
      · have hne := tm_even_ne (q + M + 1)
        have a1 := h j (by omega)
        have a2 := h (j + 1) (by omega)
        rw [show i + L + j = 2 * (q + M + 1) by omega] at a1
        rw [show i + L + (j + 1) = 2 * (q + M + 1) + 1 by omega] at a2
        rw [a1, show i + j + 1 = i + (j + 1) by omega, a2]
        exact hne
    have alt : ∀ j ≤ L, tm (i + j) = (tm i + j) % 2 := by
      intro j
      induction j with
      | zero => intro _; have := tm_le i; simp; omega
      | succ j ihj =>
        intro hj
        have h1 := ihj (by omega)
        have h2 := step j (by omega)
        have := tm_le (i + j)
        have := tm_le (i + (j + 1))
        rw [show i + (j + 1) = i + j + 1 by omega]
        rw [show i + (j + 1) = i + j + 1 by omega] at this
        omega
    have a := alt L le_rfl
    have b := h 0 (by omega)
    simp only [add_zero] at b
    have := tm_le i
    omega

def x (n : ℕ) : Fin 3 := ⟨tm (n + 1) + 1 - tm n, by have := tm_le (n + 1); omega⟩

lemma x_squarefree (i t : ℕ) (ht : 1 ≤ t) :
    ¬ ∀ j ∈ Finset.range t, x (i + j) = x (i + (j + t)) := by
  intro h
  have hD : ∀ j ≤ t, tm (i + j) + tm (i + t) = tm (i + t + j) + tm i := by
    intro j
    induction j with
    | zero => intro _; simp; omega
    | succ j ihj =>
      intro hj
      have h1 := ihj (by omega)
      have h2 := h j (Finset.mem_range.mpr (by omega))
      have h3 := congrArg Fin.val h2
      simp only [x] at h3
      rw [show i + j + 1 = i + (j + 1) by omega,
        show i + (j + t) + 1 = i + t + (j + 1) by omega,
        show i + (j + t) = i + t + j by omega] at h3
      have := tm_le (i + j)
      have := tm_le (i + (j + 1))
      have := tm_le (i + t + j)
      have := tm_le (i + t + (j + 1))
      omega
  by_cases he : tm i = tm (i + t)
  · apply tm_overlap_free t ht i
    intro j hj
    have := hD j hj
    omega
  · have hL := hD t le_rfl
    have := tm_le i
    have := tm_le (i + t)
    have := tm_le (i + t + t)
    omega

end OMA.ThueH1

theorem OMA.solution : OMA.R_arxiv_1810_01210_R1.H1 := by
  intro n _
  refine ⟨OMA.ThueH1.x, ?_⟩
  intro d hd i _ t ht _ hall
  rw [Finset.mem_Icc] at hd ht
  have hd1 : d = 1 := by omega
  subst hd1
  apply OMA.ThueH1.x_squarefree i t ht.1
  intro j hj
  have := hall j hj
  simpa using this
