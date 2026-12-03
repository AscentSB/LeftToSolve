import OMAReductions.R_Andrica_andrica_conjecture_ferreira_large_n_R3

-- Step Andrica.andrica_conjecture.ferreira_large_n.R3.H2: hypothesis H2 of reduction Andrica.andrica_conjecture.ferreira_large_n.R3
-- Credit: @AscentSB
-- H2 := ∀ m p q : ℕ, 1 ≤ m → m ^ 2 ≤ p → p < (m + 1) ^ 2 → p + 2 * m ≤ q →     (∀ a : ℕ, p < a → a < q → ¬ a.Prime) →     m ≤ ((Finset.Icc (m ^ 2) (4 * m ^ 2)).filter (fun x =>       (Finset.Ioc x (x + m)).filter Nat.Prime = ∅)).card

theorem OMA.solution : OMA.R_Andrica_andrica_conjecture_ferreira_large_n_R3.H2 := by
  intro m p q hm hp1 hp2 hq hgap
  have hp2' : p < m * m + 2 * m + 1 := by nlinarith
  have hsq : m ^ 2 = m * m := by ring
  calc m = ((Finset.range m).image (p + ·)).card := by
        rw [Finset.card_image_of_injective _ (add_right_injective p), Finset.card_range]
    _ ≤ _ := by
      apply Finset.card_le_card
      intro x hx
      simp only [Finset.mem_image, Finset.mem_range] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, ?_⟩, ?_⟩
      · rw [hsq]; nlinarith
      · ext a
        simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.notMem_empty, iff_false, not_and]
        intro h1 hpr
        exact hgap a (by omega) (by omega) hpr
