
/-! ### The two 9-vertex classes as in the statement -/

def G0lit : Finset (Finset (Fin 10)) :=
  {{0, 1, 3}, {0, 1, 4}, {0, 1, 5}, {0, 2, 3}, {0, 2, 4}, {0, 2, 5}, {0, 3, 6}, {0, 3, 7},
          {0, 3, 8}, {0, 4, 6}, {0, 4, 7}, {0, 4, 8}, {0, 5, 6}, {0, 5, 7}, {0, 5, 8}, {0, 6, 7},
          {0, 6, 8}, {0, 7, 8}, {1, 2, 3}, {1, 2, 4}, {1, 2, 5}, {1, 3, 6}, {1, 3, 7}, {1, 3, 8},
          {1, 4, 6}, {1, 4, 7}, {1, 4, 8}, {1, 5, 6}, {1, 5, 7}, {1, 5, 8}, {1, 6, 7}, {1, 6, 8},
          {1, 7, 8}, {2, 3, 6}, {2, 3, 7}, {2, 3, 8}, {2, 4, 6}, {2, 4, 7}, {2, 4, 8}, {2, 5, 6},
          {2, 5, 7}, {2, 5, 8}, {2, 6, 7}, {2, 6, 8}, {2, 7, 8}, {3, 4, 6}, {3, 4, 7}, {3, 4, 8},
          {3, 5, 6}, {3, 5, 7}, {3, 5, 8}, {4, 5, 6}, {4, 5, 7}, {4, 5, 8}}

def G1lit : Finset (Finset (Fin 10)) :=
  {{0, 1, 3}, {0, 1, 4}, {0, 1, 5}, {0, 2, 3}, {0, 2, 4}, {0, 2, 5}, {0, 2, 6}, {0, 3, 7},
          {0, 3, 8}, {0, 4, 6}, {0, 4, 7}, {0, 4, 8}, {0, 5, 6}, {0, 5, 7}, {0, 5, 8}, {0, 6, 7},
          {0, 6, 8}, {0, 7, 8}, {1, 2, 3}, {1, 2, 4}, {1, 2, 5}, {1, 2, 6}, {1, 3, 7}, {1, 3, 8},
          {1, 4, 6}, {1, 4, 7}, {1, 4, 8}, {1, 5, 6}, {1, 5, 7}, {1, 5, 8}, {1, 6, 7}, {1, 6, 8},
          {1, 7, 8}, {2, 3, 4}, {2, 3, 5}, {2, 3, 6}, {2, 4, 7}, {2, 4, 8}, {2, 5, 7}, {2, 5, 8},
          {2, 6, 7}, {2, 6, 8}, {2, 7, 8}, {3, 4, 6}, {3, 4, 7}, {3, 4, 8}, {3, 5, 6}, {3, 5, 7},
          {3, 5, 8}, {3, 6, 7}, {3, 6, 8}, {4, 5, 6}, {4, 5, 7}, {4, 5, 8}}

lemma relG0 : Rel G0lit M9_0 := by
  unfold Rel
  decide +kernel

lemma relG1 : Rel G1lit M9_1 := by
  unfold Rel
  decide +kernel

lemma card3_G0 : ∀ e ∈ G0lit, e.card = 3 := by decide +kernel

lemma card3_G1 : ∀ e ∈ G1lit, e.card = 3 := by decide +kernel

theorem final (y : Fin 10) (G : Finset (Finset (Fin 10))) (hG : ∀ e ∈ G, e.card = 3 ∧ y ∉ e)
    (hfree : ∀ K : Finset (Fin 10), K.card = 4 → ¬ K.powersetCard 3 ⊆ G) (hcard : 54 ≤ G.card) :
    ∃ σ : Equiv.Perm (Fin 10), σ y = 9 ∧ (img σ G = G0lit ∨ img σ G = G1lit) := by
  set τ := Equiv.swap y (9 : Fin 10) with hτ
  have hG' : Fam 9 (img τ G) := by
    intro e he
    unfold img at he
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
    refine ⟨by rw [Finset.card_image_of_injective _ τ.injective, (hG d hd).1], ?_⟩
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    have hzy : z ≠ y := fun h => (hG d hd).2 (h ▸ hz)
    have hne : τ z ≠ 9 := by
      intro h
      apply hzy
      apply τ.injective
      rw [h, hτ, Equiv.swap_apply_left]
    have h1 := (τ z).isLt
    have h2 : (τ z).val ≠ 9 := fun h => hne (Fin.ext h)
    omega
  obtain ⟨_, σ, hσ, M, hM, hR⟩ :=
    P9_ok (img τ G) hG' (free_img τ G hfree) (by rw [card_img]; exact hcard)
  have hc3 : ∀ e ∈ img σ (img τ G), e.card = 3 := fun e he =>
    (fam_img σ 10 (fun x _ => (σ x).isLt) _ (fun e he => ⟨(hG' e he).1, fun x _ => x.isLt⟩)
      e he).1
  refine ⟨σ * τ, ?_, ?_⟩
  · simp only [Equiv.Perm.coe_mul, Function.comp_apply, hτ, Equiv.swap_apply_left]
    exact hσ 9 (by decide)
  · rw [← img_img]
    simp only [Ms9, List.mem_cons, List.not_mem_nil, or_false] at hM
    rcases hM with rfl | rfl
    · left; exact rel_unique _ _ _ hc3 card3_G0 hR relG0
    · right; exact rel_unique _ _ _ hc3 card3_G1 hR relG1
