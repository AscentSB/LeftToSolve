import OMAReductions.R_Erdos89_erdos_89_R1_H2_R3_H2_R1

-- Step Erdos89.erdos_89.R1.H2.R3.H2.R1.H1: hypothesis H1 of reduction Erdos89.erdos_89.R1.H2.R3.H2.R1
-- Credit: @AscentSB
-- Three-pin chart: coordinates are affine in differences of squared distances to pins.

open Finset EuclideanGeometry

namespace OMA.E89

abbrev XI : Type := {p : ℝ² // ∀ i : Fin 2, IsIntegral ℤ (p i)}

lemma dsq (x p : XI) : dist x p ^ 2 = (x.val 0 - p.val 0) ^ 2 + (x.val 1 - p.val 1) ^ 2 := by
  rw [Subtype.dist_eq, EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

lemma chart [DecidableEq XI] (S : Finset XI) (A : Finset ℝ)
    (hmem : ∀ x ∈ S, ∀ p ∈ S, dist x p ^ 2 ∈ A) :
    ∃ (o u v : Fin 2 → ℝ), ∀ x ∈ S, ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A,
      ∀ i : Fin 2, x.val i = o i + (a - b) * u i + (a - c) * v i := by
  by_cases h3 : ∃ p0 ∈ S, ∃ p1 ∈ S, ∃ p2 ∈ S,
      (p1.val 0 - p0.val 0) * (p2.val 1 - p0.val 1) - (p1.val 1 - p0.val 1) * (p2.val 0 - p0.val 0) ≠ 0
  · obtain ⟨p0, h0, p1, h1, p2, h2, hdet⟩ := h3
    set e0 := p1.val 0 - p0.val 0 with he0
    set e1 := p1.val 1 - p0.val 1 with he1
    set f0 := p2.val 0 - p0.val 0 with hf0
    set f1 := p2.val 1 - p0.val 1 with hf1
    set dt := e0 * f1 - e1 * f0 with hdt
    set k1 := p0.val 0 ^ 2 + p0.val 1 ^ 2 - p1.val 0 ^ 2 - p1.val 1 ^ 2 with hk1
    set k2 := p0.val 0 ^ 2 + p0.val 1 ^ 2 - p2.val 0 ^ 2 - p2.val 1 ^ 2 with hk2
    refine ⟨![(-k1 * f1 + k2 * e1) / (2 * dt), (-k2 * e0 + k1 * f0) / (2 * dt)],
      ![f1 / (2 * dt), -f0 / (2 * dt)], ![-e1 / (2 * dt), e0 / (2 * dt)], ?_⟩
    intro x hx
    refine ⟨_, hmem x hx p0 h0, _, hmem x hx p1 h1, _, hmem x hx p2 h2, ?_⟩
    rw [dsq, dsq, dsq]
    intro i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      field_simp
      simp only [hdt, he0, he1, hf0, hf1, hk1, hk2]
      ring
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      field_simp
      simp only [hdt, he0, he1, hf0, hf1, hk1, hk2]
      ring
  · push Not at h3
    by_cases h2 : ∃ p0 ∈ S, ∃ p1 ∈ S, p0 ≠ p1
    · obtain ⟨p0, h0, p1, h1, hne⟩ := h2
      set e0 := p1.val 0 - p0.val 0 with he0
      set e1 := p1.val 1 - p0.val 1 with he1
      set k1 := p0.val 0 ^ 2 + p0.val 1 ^ 2 - p1.val 0 ^ 2 - p1.val 1 ^ 2 with hk1
      set N := e0 ^ 2 + e1 ^ 2 with hN
      have hNpos : N ≠ 0 := by
        intro hN0
        have h0' : e0 = 0 := by nlinarith [sq_nonneg e0, sq_nonneg e1]
        have h1' : e1 = 0 := by nlinarith [sq_nonneg e0, sq_nonneg e1]
        apply hne
        apply Subtype.ext
        ext i
        fin_cases i
        · simp only [Fin.zero_eta]; linarith
        · simp only [Fin.mk_one]; linarith
      refine ⟨![p0.val 0 - (k1 / 2 + (p0.val 0 * e0 + p0.val 1 * e1)) * e0 / N,
          p0.val 1 - (k1 / 2 + (p0.val 0 * e0 + p0.val 1 * e1)) * e1 / N],
        ![e0 / (2 * N), e1 / (2 * N)], ![0, 0], ?_⟩
      intro x hx
      have hcol := h3 p0 h0 p1 h1 x hx
      refine ⟨_, hmem x hx p0 h0, _, hmem x hx p1 h1, _, hmem x hx p0 h0, ?_⟩
      rw [dsq, dsq]
      rw [← he0, ← he1] at hcol
      intro i
      fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero]
        field_simp
        simp only [hN, hk1, he0, he1] at hcol ⊢
        linear_combination (-2 * (p1.val 1 - p0.val 1)) * hcol
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        field_simp
        simp only [hN, hk1, he0, he1] at hcol ⊢
        linear_combination (2 * (p1.val 0 - p0.val 0)) * hcol
    · push Not at h2
      rcases S.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
      · exact ⟨0, 0, 0, by simp⟩
      · refine ⟨p.val, 0, 0, ?_⟩
        intro x hx
        have := h2 x hx p hp
        subst this
        exact ⟨_, hmem x hx x hx, _, hmem x hx x hx, _, hmem x hx x hx, by simp⟩

end OMA.E89

theorem OMA.solution : OMA.R_Erdos89_erdos_89_R1_H2_R3_H2_R1.H1 := by
  intro S
  obtain ⟨o, u, v, h⟩ := OMA.E89.chart (S := S) (insert 0 ((distanceSet S).image (fun d => d ^ 2))) (by
    intro x hx p hp
    by_cases h : x = p
    · subst h; simp
    · refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨dist x p, ?_, rfl⟩)
      unfold distanceSet
      exact Finset.mem_image.2 ⟨(x, p), Finset.mem_offDiag.2 ⟨hx, hp, h⟩, rfl⟩)
  refine ⟨o, u, v, _, ?_, h⟩
  unfold distinctDistances
  exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_image_le)
