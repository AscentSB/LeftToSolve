import OMAReductions.R_wp_1_factorization_conjecture_R1_H2_R1

-- Step wp-1-factorization-conjecture.R1.H2.R1.H1: hypothesis H1 of reduction wp-1-factorization-conjecture.R1.H2.R1
-- Credit: @AscentSB
-- Koenig's line colouring theorem for regular bipartite graphs, by Hall's theorem and induction on the degree.

namespace OMA.Konig

open Finset

lemma core {α β : Type*} [DecidableEq α] [DecidableEq β] :
    ∀ (k : ℕ) (E : Finset (α × β)),
      (∀ a ∈ E.image Prod.fst, (E.filter (fun e => e.1 = a)).card = k) →
      (∀ b ∈ E.image Prod.snd, (E.filter (fun e => e.2 = b)).card = k) →
      ∃ f : α × β → ℕ, (∀ e ∈ E, f e < k) ∧
        ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → (e.1 = e'.1 ∨ e.2 = e'.2) → f e ≠ f e' := by
  classical
  intro k
  induction k with
  | zero =>
    intro E hL hR
    have hE : E = ∅ := by
      by_contra hne
      obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.2 hne
      have h0 := hL e.1 (Finset.mem_image_of_mem _ he)
      have h2 : e ∈ E.filter (fun e' => e'.1 = e.1) := Finset.mem_filter.2 ⟨he, rfl⟩
      rw [Finset.card_eq_zero] at h0
      rw [h0] at h2
      exact absurd h2 (Finset.notMem_empty _)
    subst hE
    exact ⟨fun _ => 0, by simp, by simp⟩
  | succ k ih =>
    intro E hL hR
    set L := E.image Prod.fst with hLdef
    set R := E.image Prod.snd with hRdef
    have hcL : E.card = L.card * (k + 1) := by
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := L)
        (fun e he => Finset.mem_image_of_mem _ he)]
      exact Finset.sum_const_nat (fun a ha => hL a ha)
    have hcR : E.card = R.card * (k + 1) := by
      rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := R)
        (fun e he => Finset.mem_image_of_mem _ he)]
      exact Finset.sum_const_nat (fun b hb => hR b hb)
    have hLR : L.card = R.card :=
      Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k) (hcL.symm.trans hcR)
    let t : {a // a ∈ L} → Finset β := fun a => (E.filter (fun e => e.1 = a.1)).image Prod.snd
    have hall : ∀ s : Finset {a // a ∈ L}, s.card ≤ (s.biUnion t).card := by
      intro s
      set T := s.biUnion t with hT
      set s' := s.image Subtype.val with hs'
      set P := E.filter (fun e => e.1 ∈ s') with hP
      set Q := E.filter (fun e => e.2 ∈ T) with hQ
      have hPQ : P ⊆ Q := by
        intro e he
        rw [hP, Finset.mem_filter] at he
        obtain ⟨heE, hes⟩ := he
        obtain ⟨a', ha', hae⟩ := Finset.mem_image.1 hes
        rw [hQ, Finset.mem_filter]
        refine ⟨heE, ?_⟩
        rw [hT, Finset.mem_biUnion]
        exact ⟨a', ha', Finset.mem_image.2 ⟨e, Finset.mem_filter.2 ⟨heE, hae.symm⟩, rfl⟩⟩
      have hPc : P.card = s.card * (k + 1) := by
        have hcs : s'.card = s.card := by
          rw [hs', Finset.card_image_of_injective _ Subtype.val_injective]
        rw [← hcs]
        refine (Finset.card_eq_sum_card_fiberwise (s := P) (f := Prod.fst) (t := s')
          (fun e he => (Finset.mem_filter.1 he).2)).trans ?_
        apply Finset.sum_const_nat
        intro a ha
        obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 ha
        rw [← hL a'.1 a'.2]
        congr 1
        ext e
        simp only [hP, Finset.mem_filter]
        constructor
        · rintro ⟨⟨heE, _⟩, he1⟩
          exact ⟨heE, he1⟩
        · rintro ⟨heE, he1⟩
          exact ⟨⟨heE, he1 ▸ ha⟩, he1⟩
      have hQc : Q.card = T.card * (k + 1) := by
        refine (Finset.card_eq_sum_card_fiberwise (s := Q) (f := Prod.snd) (t := T)
          (fun e he => (Finset.mem_filter.1 he).2)).trans ?_
        apply Finset.sum_const_nat
        intro b hb
        have hbR : b ∈ R := by
          rw [hT, Finset.mem_biUnion] at hb
          obtain ⟨a', _, hb'⟩ := hb
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hb'
          exact Finset.mem_image_of_mem _ (Finset.mem_filter.1 he).1
        rw [← hR b hbR]
        congr 1
        ext e
        simp only [hQ, Finset.mem_filter]
        constructor
        · rintro ⟨⟨heE, _⟩, he1⟩
          exact ⟨heE, he1⟩
        · rintro ⟨heE, he1⟩
          exact ⟨⟨heE, he1 ▸ hb⟩, he1⟩
      have hle := Finset.card_le_card hPQ
      rw [hPc, hQc] at hle
      exact Nat.le_of_mul_le_mul_right hle (Nat.succ_pos k)
    obtain ⟨σ, hσinj, hσ⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hall
    have hσE : ∀ a : {a // a ∈ L}, (a.1, σ a) ∈ E := by
      intro a
      obtain ⟨e, he, hes⟩ := Finset.mem_image.1 (hσ a)
      obtain ⟨heE, he1⟩ := Finset.mem_filter.1 he
      have : e = (a.1, σ a) := Prod.ext he1 hes
      exact this ▸ heE
    have himg : Finset.univ.image σ = R := by
      apply Finset.eq_of_subset_of_card_le
      · intro b hb
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hb
        exact Finset.mem_image_of_mem Prod.snd (hσE a)
      · rw [Finset.card_image_of_injective _ hσinj, Finset.card_univ, Fintype.card_coe, hLR]
    have hsurj : ∀ b ∈ R, ∃ a, σ a = b := by
      intro b hb
      rw [← himg] at hb
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hb
      exact ⟨a, rfl⟩
    set M := E.filter (fun e => ∃ h : e.1 ∈ L, σ ⟨e.1, h⟩ = e.2) with hM
    have hMmem : ∀ e, e ∈ M ↔ e ∈ E ∧ ∃ h : e.1 ∈ L, σ ⟨e.1, h⟩ = e.2 := by
      intro e
      rw [hM, Finset.mem_filter]
    have hrow : ∀ a ∈ (E \ M).image Prod.fst, ((E \ M).filter (fun e => e.1 = a)).card = k := by
      intro a ha
      obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.1 ha
      have haL : e0.1 ∈ L := Finset.mem_image_of_mem _ (Finset.mem_sdiff.1 he0).1
      have hm : (e0.1, σ ⟨e0.1, haL⟩) ∈ E.filter (fun e => e.1 = e0.1) :=
        Finset.mem_filter.2 ⟨hσE ⟨e0.1, haL⟩, rfl⟩
      have hclaim : (E \ M).filter (fun e => e.1 = e0.1) =
          (E.filter (fun e => e.1 = e0.1)).erase (e0.1, σ ⟨e0.1, haL⟩) := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_erase, hMmem]
        constructor
        · rintro ⟨⟨heE, hnM⟩, he1⟩
          refine ⟨?_, heE, he1⟩
          intro heq
          apply hnM
          subst heq
          exact ⟨heE, haL, rfl⟩
        · rintro ⟨hne, heE, he1⟩
          refine ⟨⟨heE, ?_⟩, he1⟩
          rintro ⟨_, h, hσe⟩
          apply hne
          obtain ⟨x, y⟩ := e
          simp only at he1 hσe
          subst he1
          exact Prod.ext rfl hσe.symm
      rw [hclaim, Finset.card_erase_of_mem hm, hL _ haL]
      rfl
    have hcol : ∀ b ∈ (E \ M).image Prod.snd, ((E \ M).filter (fun e => e.2 = b)).card = k := by
      intro b hb
      obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.1 hb
      have hbR : e0.2 ∈ R := Finset.mem_image_of_mem _ (Finset.mem_sdiff.1 he0).1
      obtain ⟨a0, ha0⟩ := hsurj _ hbR
      have hmE : (a0.1, e0.2) ∈ E := ha0 ▸ hσE a0
      have hm : (a0.1, e0.2) ∈ E.filter (fun e => e.2 = e0.2) :=
        Finset.mem_filter.2 ⟨hmE, rfl⟩
      have hclaim : (E \ M).filter (fun e => e.2 = e0.2) =
          (E.filter (fun e => e.2 = e0.2)).erase (a0.1, e0.2) := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_erase, hMmem]
        constructor
        · rintro ⟨⟨heE, hnM⟩, he1⟩
          refine ⟨?_, heE, he1⟩
          intro heq
          apply hnM
          subst heq
          exact ⟨heE, a0.2, ha0⟩
        · rintro ⟨hne, heE, he1⟩
          refine ⟨⟨heE, ?_⟩, he1⟩
          rintro ⟨_, h, hσe⟩
          apply hne
          have h1 : σ ⟨e.1, h⟩ = σ a0 := by rw [hσe, he1, ha0]
          have h2 := hσinj h1
          have h3 : e.1 = a0.1 := congrArg Subtype.val h2
          exact Prod.ext h3 he1
      rw [hclaim, Finset.card_erase_of_mem hm, hR _ hbR]
      rfl
    obtain ⟨f', hlt', hne'⟩ := ih (E \ M) hrow hcol
    refine ⟨fun e => if e ∈ M then k else f' e, ?_, ?_⟩
    · intro e he
      by_cases heM : e ∈ M
      · simp [heM]
      · simp only [heM, if_false]
        exact Nat.lt_succ_of_lt (hlt' e (Finset.mem_sdiff.2 ⟨he, heM⟩))
    · intro e he e' he' hee' hshare
      by_cases heM : e ∈ M <;> by_cases heM' : e' ∈ M
      · exfalso
        apply hee'
        obtain ⟨_, h, hσe⟩ := (hMmem e).1 heM
        obtain ⟨_, h', hσe'⟩ := (hMmem e').1 heM'
        rcases hshare with h1 | h2
        · have : (⟨e.1, h⟩ : {a // a ∈ L}) = ⟨e'.1, h'⟩ := Subtype.ext h1
          rw [this] at hσe
          exact Prod.ext h1 (hσe.symm.trans hσe')
        · have h1 : σ ⟨e.1, h⟩ = σ ⟨e'.1, h'⟩ := by rw [hσe, hσe', h2]
          have h3 : e.1 = e'.1 := congrArg Subtype.val (hσinj h1)
          exact Prod.ext h3 h2
      · simp only [heM, heM', if_true, if_false]
        exact (hlt' e' (Finset.mem_sdiff.2 ⟨he', heM'⟩)).ne'
      · simp only [heM, heM', if_true, if_false]
        exact (hlt' e (Finset.mem_sdiff.2 ⟨he, heM⟩)).ne
      · simp only [heM, heM', if_false]
        exact hne' e (Finset.mem_sdiff.2 ⟨he, heM⟩) e' (Finset.mem_sdiff.2 ⟨he', heM'⟩) hee' hshare

lemma fin2 : ∀ x y : Fin 2, x ≠ y → y ≠ 0 → x = 0 := by decide

theorem konig {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (hreg : G.IsRegularOfDegree k) (C : G.Coloring (Fin 2)) :
    Nonempty (G.lineGraph.Coloring (Fin k)) := by
  classical
  set E : Finset (V × V) := Finset.univ.filter (fun p => G.Adj p.1 p.2 ∧ C p.1 = 0) with hE
  have hEmem : ∀ p, p ∈ E ↔ G.Adj p.1 p.2 ∧ C p.1 = 0 := by
    intro p
    simp [hE]
  have hEprop : ∀ p ∈ E, C p.1 = 0 ∧ C p.2 ≠ 0 := by
    intro p hp
    obtain ⟨hadj, hc⟩ := (hEmem p).1 hp
    exact ⟨hc, fun h => C.valid hadj (hc.trans h.symm)⟩
  have hrow : ∀ a ∈ E.image Prod.fst, (E.filter (fun e => e.1 = a)).card = k := by
    intro a ha
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ha
    have hc : C p.1 = 0 := ((hEmem p).1 hp).2
    rw [← hreg p.1, ← G.card_neighborFinset_eq_degree]
    have : E.filter (fun e => e.1 = p.1) = (G.neighborFinset p.1).image (fun b => (p.1, b)) := by
      ext e
      simp only [Finset.mem_filter, hEmem, Finset.mem_image, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨⟨hadj, _⟩, he1⟩
        exact ⟨e.2, he1 ▸ hadj, Prod.ext he1.symm rfl⟩
      · rintro ⟨b, hb, rfl⟩
        exact ⟨⟨hb, hc⟩, rfl⟩
    rw [this, Finset.card_image_of_injective _ (fun b b' h => (Prod.ext_iff.1 h).2)]
  have hcol : ∀ b ∈ E.image Prod.snd, (E.filter (fun e => e.2 = b)).card = k := by
    intro b hb
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hb
    have hc : C p.2 ≠ 0 := (hEprop p hp).2
    rw [← hreg p.2, ← G.card_neighborFinset_eq_degree]
    have : E.filter (fun e => e.2 = p.2) = (G.neighborFinset p.2).image (fun a => (a, p.2)) := by
      ext e
      simp only [Finset.mem_filter, hEmem, Finset.mem_image, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨⟨hadj, _⟩, he2⟩
        exact ⟨e.1, (he2 ▸ hadj).symm, Prod.ext rfl he2.symm⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨⟨ha.symm, fin2 _ _ (C.valid ha.symm) hc⟩, rfl⟩
    rw [this, Finset.card_image_of_injective _ (fun a a' h => (Prod.ext_iff.1 h).1)]
  obtain ⟨f, hlt, hne⟩ := core k E hrow hcol
  let g : V → V → ℕ := fun a b =>
    if C a = 0 ∧ C b ≠ 0 then f (a, b) else if C b = 0 ∧ C a ≠ 0 then f (b, a) else 0
  have gsymm : ∀ a b, g a b = g b a := by
    intro a b
    simp only [g]
    split_ifs <;> first | rfl | (exfalso; tauto)
  let F : Sym2 V → ℕ := Sym2.lift ⟨g, gsymm⟩
  have key : ∀ e : Sym2 V, e ∈ G.edgeSet → ∃ p ∈ E, e = s(p.1, p.2) ∧ F e = f p := by
    intro e
    refine Sym2.ind (fun a b => ?_) e
    intro hadj
    rw [SimpleGraph.mem_edgeSet] at hadj
    have hv := C.valid hadj
    by_cases ha : C a = 0
    · have hb : C b ≠ 0 := fun h => hv (ha.trans h.symm)
      refine ⟨(a, b), (hEmem _).2 ⟨hadj, ha⟩, rfl, ?_⟩
      show g a b = f (a, b)
      simp [g, ha, hb]
    · have hb : C b = 0 := fin2 (C b) (C a) hv.symm ha
      refine ⟨(b, a), (hEmem _).2 ⟨hadj.symm, hb⟩, Sym2.eq_swap, ?_⟩
      show g a b = f (b, a)
      simp [g, ha, hb]
  refine ⟨SimpleGraph.Coloring.mk (fun e => ⟨F e.1, ?_⟩) ?_⟩
  · obtain ⟨p, hp, _, hF⟩ := key e.1 e.2
    rw [hF]
    exact hlt p hp
  · intro e1 e2 hadj heq
    rw [SimpleGraph.lineGraph_adj_iff_exists] at hadj
    obtain ⟨hne12, v, hv1, hv2⟩ := hadj
    obtain ⟨p, hp, hpe, hFp⟩ := key e1.1 e1.2
    obtain ⟨q, hq, hqe, hFq⟩ := key e2.1 e2.2
    have hval : F e1.1 = F e2.1 := congrArg Fin.val heq
    rw [hFp, hFq] at hval
    have hpq : p ≠ q := by
      rintro rfl
      exact hne12 (Subtype.ext (hpe.trans hqe.symm))
    refine hne p hp q hq hpq ?_ hval
    rw [hpe, Sym2.mem_iff] at hv1
    rw [hqe, Sym2.mem_iff] at hv2
    obtain ⟨hp1, hp2⟩ := hEprop p hp
    obtain ⟨hq1, hq2⟩ := hEprop q hq
    rcases hv1 with h1 | h1 <;> rcases hv2 with h2 | h2
    · left
      exact h1.symm.trans h2
    · exfalso
      rw [← h1, h2] at hp1
      exact hq2 hp1
    · exfalso
      rw [← h1, h2] at hp2
      exact hp2 hq1
    · right
      exact h1.symm.trans h2

end OMA.Konig

theorem OMA.solution : OMA.R_wp_1_factorization_conjecture_R1_H2_R1.H1 := by
  intro n k _ _ _ _ _ G _ hreg _ hcol
  obtain ⟨C⟩ := hcol
  exact OMA.Konig.konig G k hreg C
