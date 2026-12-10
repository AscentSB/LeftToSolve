
lemma cntb_eq_card (p : ℕ → Bool) (n : ℕ) :
    cntb p n = ((Finset.range n).filter (fun i => p i = true)).card := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cntb, ih, Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp)]
    · simp

def L36 : List (Finset (Fin 10)) := [{0, 1}, {0, 2}, {0, 3}, {0, 4}, {0, 5}, {0, 6}, {0, 7}, {0, 8}, {1, 2}, {1, 3}, {1, 4}, {1, 5}, {1, 6}, {1, 7}, {1, 8}, {2, 3}, {2, 4}, {2, 5}, {2, 6}, {2, 7}, {2, 8}, {3, 4}, {3, 5}, {3, 6}, {3, 7}, {3, 8}, {4, 5}, {4, 6}, {4, 7}, {4, 8}, {5, 6}, {5, 7}, {5, 8}, {6, 7}, {6, 8}, {7, 8}]

lemma pairs_complete : ∀ s : Finset (Fin 10), s.card = 2 → 9 ∉ s → s ∈ L36 := by
  decide +kernel

lemma link_card_le (F : Finset (Finset (Fin 10))) (hF : ∀ e ∈ F, e.card = 3) :
    (F.filter (fun e => (9 : Fin 10) ∈ e)).card ≤
      cntb (fun i => decide (insert 9 (L36.getD i ∅) ∈ F)) 36 := by
  rw [cntb_eq_card]
  apply Finset.card_le_card_of_injOn (fun e => L36.idxOf (e.erase 9))
  · intro e he
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at he
    obtain ⟨heF, h9⟩ := he
    have hmem : e.erase 9 ∈ L36 := pairs_complete _ (by rw [Finset.card_erase_of_mem h9, hF e heF])
      (Finset.notMem_erase 9 e)
    have hlt : L36.idxOf (e.erase 9) < L36.length := List.idxOf_lt_length_iff.mpr hmem
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq, decide_eq_true_eq]
    refine ⟨by simpa [L36] using hlt, ?_⟩
    rw [List.getD_eq_getElem _ _ hlt, List.getElem_idxOf hlt, Finset.insert_erase h9]
    exact heF
  · intro a ha b hb hab
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at ha hb
    have hma : a.erase 9 ∈ L36 := pairs_complete _ (by rw [Finset.card_erase_of_mem ha.2, hF a ha.1])
      (Finset.notMem_erase 9 a)
    have hmb : b.erase 9 ∈ L36 := pairs_complete _ (by rw [Finset.card_erase_of_mem hb.2, hF b hb.1])
      (Finset.notMem_erase 9 b)
    have h1 : a.erase 9 = b.erase 9 := by
      have ha' := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hma)
      have hb' := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hmb)
      simp only at hab
      rw [← ha', ← hb']
      simp only [hab]
    rw [← Finset.insert_erase ha.2, ← Finset.insert_erase hb.2, h1]
