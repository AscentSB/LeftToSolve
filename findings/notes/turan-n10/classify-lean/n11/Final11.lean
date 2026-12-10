
theorem final (F : Finset (Finset (Fin 11))) (hF : ∀ e ∈ F, e.card = 3)
    (hfree : ∀ K : Finset (Fin 11), K.card = 4 → ¬ K.powersetCard 3 ⊆ F) (hc : F.card = 103)
    (hdeg : ∃ w : Fin 11, (F.filter fun e => w ∈ e).card = 29 ∧
      ∀ v : Fin 11, v ≠ w → (F.filter fun e => v ∈ e).card = 28) : False := by
  obtain ⟨w, -, hv⟩ := hdeg
  have hex : ∃ v : Fin 11, v ≠ w := by
    by_cases h : w = 0
    · exact ⟨1, by rw [h]; decide⟩
    · exact ⟨0, fun e => h e.symm⟩
  obtain ⟨v, hvw⟩ := hex
  have hdv := hv v hvw
  have hfm : (fv 10).val = 10 := rfl
  have hF11 : Fam 11 F := fun e he => ⟨hF e he, fun x _ => x.isLt⟩
  set τ := Equiv.swap v (fv 10) with hτ
  have hG1 : Fam 11 (img τ F) := fam_img τ 11 (fun x _ => (τ x).isLt) F hF11
  have hfree1 := free_img τ F hfree
  have hτm : τ.symm (fv 10) = v := by rw [hτ, Equiv.symm_swap, Equiv.swap_apply_right]
  have hdeg1 : ((img τ F).filter (fun e => fv 10 ∈ e)).card = 28 := by
    rw [filter_mem_img, card_img, hτm, hdv]
  set Gm := (img τ F).filter (fun e => fv 10 ∉ e) with hGm
  have hsplit : ((img τ F).filter (fun e => fv 10 ∈ e)).card + Gm.card = (img τ F).card :=
    Finset.card_filter_add_card_filter_not (s := img τ F) (p := fun e => fv 10 ∈ e)
  have hGmF : Fam 10 Gm := by
    intro e he
    rw [hGm, Finset.mem_filter] at he
    refine ⟨(hG1 e he.1).1, fun x hx => val_lt_of_ne (by norm_num) ((hG1 e he.1).2 x hx) ?_⟩
    rintro rfl
    exact he.2 hx
  have hfreem : K4free Gm := fun K hK hs => hfree1 K hK (hs.trans (Finset.filter_subset _ _))
  have hcardG1 := card_img τ F
  have hEm : 75 ≤ Gm.card := by omega
  obtain ⟨σ, hσ, p, hp, -, hR⟩ := P10_ok Gm hGmF hfreem hEm
  have hσm : σ (fv 10) = fv 10 := hσ _ (by rw [hfm])
  have hσs : σ.symm (fv 10) = fv 10 := by
    rw [Equiv.symm_apply_eq]; exact hσm.symm
  have hG2 : Fam 11 (img σ (img τ F)) := fam_img σ 11 (fun x _ => (σ x).isLt) _ hG1
  have hfree2 := free_img σ _ hfree1
  have hout : (img σ (img τ F)).filter (fun e => fv 10 ∉ e) = img σ Gm := by
    rw [filter_nmem_img, hσs]
  have hin : ((img σ (img τ F)).filter (fun e => fv 10 ∈ e)).card = 28 := by
    rw [filter_mem_img, card_img, hσs, hdeg1]
  have hb := bound10 p hp _ hG2 hfree2 (by rw [hout]; exact hR)
  omega
