
def GSET : Finset (Finset (Fin 10)) := GSET_LITERAL

def CLS : List (ℕ × ℕ × ℕ) := CLS_LITERAL

def CERT : Cert := CERT_LITERAL

theorem cert_ok : check CLS 21 0 0 CERT = true := by decide +kernel

lemma table : ∀ c ∈ CLS,
    (L36.getD c.1 ∅ ∪ L36.getD c.2.2 ∅) ∈ GSET ∧
    (insert 9 (L36.getD c.1 ∅ ∪ L36.getD c.2.2 ∅)).card = 4 ∧
    (insert 9 (L36.getD c.1 ∅ ∪ L36.getD c.2.2 ∅)).powersetCard 3 ⊆
      {L36.getD c.1 ∅ ∪ L36.getD c.2.2 ∅, insert 9 (L36.getD c.1 ∅),
        insert 9 (L36.getD c.2.1 ∅), insert 9 (L36.getD c.2.2 ∅)} := by
  decide +kernel

theorem link_bound (F : Finset (Finset (Fin 10)))
    (hF : ∀ e ∈ F, e.card = 3)
    (hfree : ∀ K : Finset (Fin 10), K.card = 4 → ¬ K.powersetCard 3 ⊆ F)
    (hG : F.filter (fun e => (9 : Fin 10) ∉ e) = GSET) :
    (F.filter (fun e => (9 : Fin 10) ∈ e)).card ≤ 21 := by
  refine (link_card_le F hF).trans ?_
  apply check_sound CLS 21 _ _ CERT 0 0 ⟨by simp, by simp⟩ cert_ok
  intro i j k hm ⟨hi, hj, hk⟩
  obtain ⟨ht, hcard, hsub⟩ := table (i, j, k) hm
  have htF : L36.getD i ∅ ∪ L36.getD k ∅ ∈ F := by
    have : L36.getD i ∅ ∪ L36.getD k ∅ ∈ F.filter (fun e => (9 : Fin 10) ∉ e) := by
      rw [hG]; exact ht
    exact (Finset.mem_filter.mp this).1
  apply hfree _ hcard
  refine hsub.trans ?_
  intro s hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  simp only [decide_eq_true_eq] at hi hj hk
  rcases hs with rfl | rfl | rfl | rfl <;> assumption
