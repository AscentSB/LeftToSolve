
/-! ### Relabelling -/

lemma img_inj (σ : Equiv.Perm (Fin 11)) :
    Function.Injective (fun e : Finset (Fin 11) => e.image σ) := by
  intro a b h
  have := congrArg (fun e : Finset (Fin 11) => e.image σ.symm) h
  simpa [Finset.image_image] using this

lemma mem_img (σ : Equiv.Perm (Fin 11)) (F : Finset (Finset (Fin 11))) (e : Finset (Fin 11)) :
    e ∈ img σ F ↔ e.image σ.symm ∈ F := by
  unfold img
  rw [Finset.mem_image]
  constructor
  · rintro ⟨d, hd, rfl⟩
    simpa [Finset.image_image] using hd
  · intro h
    exact ⟨_, h, by simp [Finset.image_image]⟩

lemma card_img (σ : Equiv.Perm (Fin 11)) (F : Finset (Finset (Fin 11))) :
    (img σ F).card = F.card :=
  Finset.card_image_of_injective _ (img_inj σ)

lemma img_img (σ τ : Equiv.Perm (Fin 11)) (F : Finset (Finset (Fin 11))) :
    img σ (img τ F) = img (σ * τ) F := by
  unfold img
  rw [Finset.image_image]
  congr 1
  funext e
  simp [Finset.image_image, Function.comp_def, Equiv.Perm.coe_mul]

lemma free_img (σ : Equiv.Perm (Fin 11)) (F : Finset (Finset (Fin 11))) (hfree : K4free F) :
    K4free (img σ F) := by
  intro K hK hsub
  apply hfree (K.image σ.symm) (by rw [Finset.card_image_of_injective _ σ.symm.injective, hK])
  intro t ht
  rw [Finset.mem_powersetCard] at ht
  have ht' : t.image σ ∈ K.powersetCard 3 := by
    rw [Finset.mem_powersetCard]
    refine ⟨?_, by rw [Finset.card_image_of_injective _ σ.injective, ht.2]⟩
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (ht.1 hz)
    simpa using hw
  have := (mem_img σ F _).mp (hsub ht')
  simpa [Finset.image_image] using this

lemma mem_image_symm (σ : Equiv.Perm (Fin 11)) (w : Fin 11) (d : Finset (Fin 11)) :
    σ.symm w ∈ d.image σ.symm ↔ w ∈ d := by
  simp

lemma filter_mem_img (σ : Equiv.Perm (Fin 11)) (F : Finset (Finset (Fin 11))) (w : Fin 11) :
    (img σ F).filter (fun e => w ∈ e) = img σ (F.filter (fun e => σ.symm w ∈ e)) := by
  ext d
  simp only [Finset.mem_filter, mem_img, mem_image_symm]

lemma filter_nmem_img (σ : Equiv.Perm (Fin 11)) (F : Finset (Finset (Fin 11))) (w : Fin 11) :
    (img σ F).filter (fun e => w ∉ e) = img σ (F.filter (fun e => σ.symm w ∉ e)) := by
  ext d
  simp only [Finset.mem_filter, mem_img, mem_image_symm]

lemma fam_img (σ : Equiv.Perm (Fin 11)) (k : ℕ) (hσ : ∀ x : Fin 11, x.val < k → (σ x).val < k)
    (F : Finset (Finset (Fin 11))) (hF : Fam k F) : Fam k (img σ F) := by
  intro e he
  unfold img at he
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
  refine ⟨by rw [Finset.card_image_of_injective _ σ.injective, (hF d hd).1], ?_⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  exact hσ y ((hF d hd).2 y hy)

lemma fix_lt (σ : Equiv.Perm (Fin 11)) (k : ℕ) (h : ∀ x : Fin 11, k ≤ x.val → σ x = x)
    (x : Fin 11) (hx : x.val < k) : (σ x).val < k := by
  by_contra hc
  push Not at hc
  have h1 := h (σ x) hc
  have h2 := σ.injective h1
  rw [h2] at hc
  omega

lemma swap_lt (v w : Fin 11) (k : ℕ) (hv : v.val < k) (hw : w.val < k) (x : Fin 11)
    (hx : x.val < k) : (Equiv.swap v w x).val < k := by
  rw [Equiv.swap_apply_def]
  split_ifs <;> assumption

lemma exists_low (m : ℕ) (hm : m ≤ 10) (G : Finset (Finset (Fin 11))) (hG : Fam (m + 1) G) :
    ∃ v : Fin 11, v.val < m + 1 ∧ (m + 1) * (G.filter (fun e => v ∈ e)).card ≤ 3 * G.card := by
  set S := (Finset.univ : Finset (Fin 11)).filter (fun x => x.val < m + 1) with hSdef
  have hS : S.card = m + 1 := by
    have : ∀ k ≤ 11, ((Finset.univ : Finset (Fin 11)).filter (fun x => x.val < k)).card = k := by
      decide
    exact this (m + 1) (by omega)
  have hsum : ∑ x ∈ S, (G.filter (fun e => x ∈ e)).card = 3 * G.card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    have h : ∀ e ∈ G, (∑ x ∈ S, if x ∈ e then 1 else 0) = 3 := by
      intro e he
      rw [Finset.sum_boole, Nat.cast_id]
      have : S.filter (fun x => x ∈ e) = e := by
        ext x
        simp only [hSdef, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
        intro hx
        exact (hG e he).2 x hx
      rw [this, (hG e he).1]
    rw [Finset.sum_congr rfl h, Finset.sum_const, smul_eq_mul, mul_comm]
  have hne : S.Nonempty := ⟨fv 0, by simp [hSdef, fv]⟩
  obtain ⟨v, hv, hle⟩ := Finset.exists_le_of_sum_le (s := S)
    (f := fun x => (m + 1) * (G.filter (fun e => x ∈ e)).card) (g := fun _ => 3 * G.card) hne
    (by rw [← Finset.mul_sum, hsum, Finset.sum_const, hS, smul_eq_mul])
  exact ⟨v, (Finset.mem_filter.mp hv).2, hle⟩

/-! ### One extension step -/

def TabB (m M : ℕ) (c : ℕ × ℕ × ℕ) : Bool :=
  decide ((PL.getD c.1 (0, 0)).1 < (PL.getD c.1 (0, 0)).2 ∧
    (PL.getD c.1 (0, 0)).2 < (PL.getD c.2.2 (0, 0)).2 ∧ (PL.getD c.2.2 (0, 0)).2 < m ∧
    M.testBit (code (fv (PL.getD c.1 (0, 0)).1) (fv (PL.getD c.1 (0, 0)).2)
      (fv (PL.getD c.2.2 (0, 0)).2)) = true ∧
    PLf.getD c.1 ∅ = {fv (PL.getD c.1 (0, 0)).1, fv (PL.getD c.1 (0, 0)).2} ∧
    PLf.getD c.2.1 ∅ = {fv (PL.getD c.1 (0, 0)).1, fv (PL.getD c.2.2 (0, 0)).2} ∧
    PLf.getD c.2.2 ∅ = {fv (PL.getD c.1 (0, 0)).2, fv (PL.getD c.2.2 (0, 0)).2})

lemma k4sub : ∀ a b c d : Fin 11, a < b → b < c → c < d →
    ({a, b, c, d} : Finset (Fin 11)).card = 4 ∧
    ({a, b, c, d} : Finset (Fin 11)).powersetCard 3 ⊆
      {{a, b, c}, insert d {a, b}, insert d {a, c}, insert d {b, c}} := by
  decide +kernel

lemma pl_spec : ∀ m < 11, ∀ p < m * (m - 1) / 2,
    fv m ∉ PLf.getD p ∅ ∧ PLf.idxOf (PLf.getD p ∅) = p := by
  decide +kernel

lemma link_card_ge (m : ℕ) (hm : m ≤ 10) (F : Finset (Finset (Fin 11))) :
    cntb (lk m F) (m * (m - 1) / 2) ≤ (F.filter (fun e => fv m ∈ e)).card := by
  rw [cntb_eq_card]
  apply Finset.card_le_card_of_injOn (fun p => insert (fv m) (PLf.getD p ∅))
  · intro p hp
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq, lk,
      decide_eq_true_eq] at hp
    simp only [Finset.coe_filter, Set.mem_setOf_eq]
    exact ⟨hp.2, Finset.mem_insert_self _ _⟩
  · intro p hp q hq hpq
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hp hq
    have h1 := pl_spec m (by omega) p hp.1
    have h2 := pl_spec m (by omega) q hq.1
    have := congrArg (fun e => e.erase (fv m)) hpq
    simp only [Finset.erase_insert h1.1, Finset.erase_insert h2.1] at this
    rw [← h1.2, ← h2.2, this]

def LinkP (m E' M cM : ℕ) (Ms' : List (ℕ × ℕ)) : Prop :=
  ∀ F : Finset (Finset (Fin 11)), Fam (m + 1) F → K4free F →
    Rel (F.filter (fun e => fv m ∉ e)) M → (F.filter (fun e => fv m ∉ e)).card = cM →
    E' ≤ F.card → ∃ σ : Equiv.Perm (Fin 11),
      (∀ x : Fin 11, m + 1 ≤ x.val → σ x = x) ∧ ∃ p ∈ Ms', F.card = p.2 ∧ Rel (img σ F) p.1

lemma clause_ok (m : ℕ) (hm : m ≤ 10) (M : ℕ) (cls : List (ℕ × ℕ × ℕ))
    (htab : cls.all (TabB m M) = true) (F : Finset (Finset (Fin 11))) (hfree : K4free F)
    (hR : Rel (F.filter (fun e => fv m ∉ e)) M) :
    ∀ i j k, (i, j, k) ∈ cls → ¬ (lk m F i = true ∧ lk m F j = true ∧ lk m F k = true) := by
  have hfm : (fv m).val = m := fv_val (by omega)
  intro i j k hq ⟨hi, hj, hk⟩
  have ht := List.all_eq_true.mp htab _ hq
  simp only [TabB, decide_eq_true_eq] at ht
  generalize (PL.getD i (0, 0)).1 = a at ht
  generalize (PL.getD i (0, 0)).2 = b at ht
  generalize (PL.getD k (0, 0)).2 = d at ht
  obtain ⟨hab, hbd, hdm, hM, h1, h2, h3⟩ := ht
  have ha : (fv a).val = a := fv_val (by omega)
  have hb : (fv b).val = b := fv_val (by omega)
  have hd : (fv d).val = d := fv_val (by omega)
  have hne : ∀ u v : Fin 11, u.val ≠ v.val → u ≠ v := fun u v h e => h (congrArg Fin.val e)
  have habd : ({fv a, fv b, fv d} : Finset (Fin 11)) ∈ F := by
    have := (hR (fv a) (fv b) (fv d) (hne _ _ (by omega)) (hne _ _ (by omega))
      (hne _ _ (by omega))).mpr hM
    exact (Finset.mem_filter.mp this).1
  obtain ⟨hc4, hsub⟩ := k4sub (fv a) (fv b) (fv d) (fv m) (Fin.lt_def.mpr (by omega))
    (Fin.lt_def.mpr (by omega)) (Fin.lt_def.mpr (by omega))
  apply hfree _ hc4
  refine hsub.trans ?_
  intro s hs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  simp only [lk, decide_eq_true_eq, h1, h2, h3] at hi hj hk
  rcases hs with rfl | rfl | rfl | rfl <;> assumption

theorem link_step (m : ℕ) (hm : m ≤ 10) (B M cM E' : ℕ) (Ms' : List (ℕ × ℕ))
    (cls : List (ℕ × ℕ × ℕ)) (cert : List ℕ)
    (tab : List (ℕ × List ℕ × List ℕ × ℕ × ℕ)) (hB : cM + B + 1 = E')
    (hcert : (chk cls B (m * (m - 1) / 2) (tab.map (·.1)) 100 (toks cert) 0 0).isSome = true)
    (htab : cls.all (TabB m M) = true)
    (hsol : tab.all (solB m M cM (m * (m - 1) / 2) Ms') = true) : LinkP m E' M cM Ms' := by
  intro F hF hfree hR hcM hcard
  have hcl := clause_ok m hm M cls htab F hfree hR
  have hsplit : (F.filter (fun e => fv m ∈ e)).card + (F.filter (fun e => fv m ∉ e)).card =
      F.card := Finset.card_filter_add_card_filter_not (s := F) (p := fun e => fv m ∈ e)
  have hle := link_card_le m hm F hF
  have hge := link_card_ge m hm F
  have hinv : Inv (lk m F) 0 0 := ⟨by simp, by simp⟩
  have hlow : B + 1 ≤ cntb (lk m F) (m * (m - 1) / 2) := by omega
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hcert
  obtain ⟨t, htS, htc, hteq⟩ :=
    chk_sound _ (m * (m - 1) / 2) (lk m F) hcl B _ 100 _ 0 0 r hinv hr hlow
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp htS
  have hsB := List.all_eq_true.mp hsol s hs
  simp only [solB, Bool.and_eq_true, decide_eq_true_eq] at hsB
  obtain ⟨⟨⟨⟨hp, hfix⟩, hM'⟩, hcs⟩, hiso⟩ := hsB
  have hcnt : cntb (lk m F) (m * (m - 1) / 2) = cntb s.1.testBit (m * (m - 1) / 2) :=
    cntb_congr hteq
  set σ := mkPerm s.2.1 s.2.2.1 hp with hσ
  refine ⟨σ, hfix, (s.2.2.2.1, s.2.2.2.2), List.elem_iff.mp hM', by simp only; omega, ?_⟩
  intro a b c hab hac hbc
  rw [mem_img]
  have himg : ({a, b, c} : Finset (Fin 11)).image σ.symm = {σ.symm a, σ.symm b, σ.symm c} := by
    simp [Finset.image_insert, Finset.image_singleton]
  rw [himg]
  have hi := hiso a b c hab hac hbc
  change memF m M s.1 (σ.symm a) (σ.symm b) (σ.symm c) = _ at hi
  rw [memF_correct m hm F hF M s.1 hR hteq (σ.symm a) (σ.symm b) (σ.symm c)
    (fun h => hab (σ.symm.injective h)) (fun h => hac (σ.symm.injective h))
    (fun h => hbc (σ.symm.injective h)), hi]

def BoundP (m B M : ℕ) : Prop :=
  ∀ F : Finset (Finset (Fin 11)), Fam (m + 1) F → K4free F →
    Rel (F.filter (fun e => fv m ∉ e)) M → (F.filter (fun e => fv m ∈ e)).card ≤ B

theorem bound_step (m : ℕ) (hm : m ≤ 10) (B M : ℕ)
    (cls : List (ℕ × ℕ × ℕ)) (cert : List ℕ)
    (hcert : (chk cls B (m * (m - 1) / 2) [] 100 (toks cert) 0 0).isSome = true)
    (htab : cls.all (TabB m M) = true) : BoundP m B M := by
  intro F hF hfree hR
  have hcl := clause_ok m hm M cls htab F hfree hR
  have hle := link_card_le m hm F hF
  by_contra hc
  have hlow : B + 1 ≤ cntb (lk m F) (m * (m - 1) / 2) := by omega
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hcert
  obtain ⟨t, htS, -⟩ :=
    chk_sound _ (m * (m - 1) / 2) (lk m F) hcl B _ 100 _ 0 0 r ⟨by simp, by simp⟩ hr hlow
  simp at htS

def P (m E : ℕ) (Ms : List (ℕ × ℕ)) : Prop :=
  ∀ G : Finset (Finset (Fin 11)), Fam m G → K4free G → E ≤ G.card →
    ∃ σ : Equiv.Perm (Fin 11), (∀ x : Fin 11, m ≤ x.val → σ x = x) ∧
      ∃ p ∈ Ms, G.card = p.2 ∧ Rel (img σ G) p.1

theorem step (m E E' : ℕ) (Ms Ms' : List (ℕ × ℕ)) (hm : m ≤ 10)
    (harith : ∀ g k, (m + 1) * k ≤ 3 * g → E' ≤ g → E + k ≤ g)
    (hlink : ∀ p ∈ Ms, LinkP m E' p.1 p.2 Ms') (hP : P m E Ms) : P (m + 1) E' Ms' := by
  intro G hG hfree hE
  obtain ⟨v, hv, hdeg⟩ := exists_low m hm G hG
  have hfm : (fv m).val = m := fv_val (by omega)
  set τ := Equiv.swap v (fv m) with hτ
  have hG1 : Fam (m + 1) (img τ G) :=
    fam_img τ (m + 1) (swap_lt v (fv m) (m + 1) hv (by omega)) G hG
  have hfree1 := free_img τ G hfree
  have hτm : τ.symm (fv m) = v := by rw [hτ, Equiv.symm_swap, Equiv.swap_apply_right]
  have hdeg1 : ((img τ G).filter (fun e => fv m ∈ e)).card = (G.filter (fun e => v ∈ e)).card := by
    rw [filter_mem_img, card_img, hτm]
  set Gm := (img τ G).filter (fun e => fv m ∉ e) with hGm
  have hsplit : ((img τ G).filter (fun e => fv m ∈ e)).card + Gm.card = (img τ G).card :=
    Finset.card_filter_add_card_filter_not (s := img τ G) (p := fun e => fv m ∈ e)
  have hGmF : Fam m Gm := by
    intro e he
    rw [hGm, Finset.mem_filter] at he
    refine ⟨(hG1 e he.1).1, fun x hx => val_lt_of_ne hm ((hG1 e he.1).2 x hx) ?_⟩
    rintro rfl
    exact he.2 hx
  have hfreem : K4free Gm := fun K hK hs => hfree1 K hK (hs.trans (Finset.filter_subset _ _))
  have hcardG1 := card_img τ G
  have hEm : E ≤ Gm.card := by
    have := harith G.card _ hdeg hE
    omega
  obtain ⟨σ, hσ, p, hp, hGmc, hR⟩ := hP Gm hGmF hfreem hEm
  have hσm : σ (fv m) = fv m := hσ _ (by rw [hfm])
  have hσs : σ.symm (fv m) = fv m := by
    rw [Equiv.symm_apply_eq]; exact hσm.symm
  have hG2 : Fam (m + 1) (img σ (img τ G)) := by
    apply fam_img σ (m + 1) _ _ hG1
    intro x hx
    by_cases hxm : x.val < m
    · have := fix_lt σ m hσ x hxm; omega
    · rw [hσ x (by omega)]; exact hx
  have hfree2 := free_img σ _ hfree1
  have hout : (img σ (img τ G)).filter (fun e => fv m ∉ e) = img σ Gm := by
    rw [filter_nmem_img, hσs]
  have hc2 : ((img σ (img τ G)).filter (fun e => fv m ∉ e)).card = p.2 := by
    rw [hout, card_img, hGmc]
  have hE2 : E' ≤ (img σ (img τ G)).card := by rw [card_img, card_img]; exact hE
  obtain ⟨σ', hσ', p', hp', hc', hR'⟩ :=
    hlink p hp _ hG2 hfree2 (by rw [hout]; exact hR) hc2 hE2
  refine ⟨σ' * σ * τ, ?_, p', hp', ?_, ?_⟩
  · intro x hx
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    have hxv : x ≠ v := by rintro rfl; omega
    have hxm : x ≠ fv m := by rintro rfl; omega
    rw [hτ, Equiv.swap_apply_of_ne_of_ne hxv hxm, hσ x (by omega), hσ' x hx]
  · rw [card_img, card_img] at hc'; exact hc'
  · rw [← img_img, ← img_img]
    exact hR'

/-! ### Base and final bridge -/

def M3 : ℕ := 2 ^ 13 + 2 ^ 23 + 2 ^ 123 + 2 ^ 143 + 2 ^ 243 + 2 ^ 253

theorem base : P 3 1 [(M3, 1)] := by
  intro G hG _ hE
  have h3 : ∀ x : Fin 11, x.val < 3 → x ∈ ({0, 1, 2} : Finset (Fin 11)) := by decide
  have hsub : G ⊆ {{0, 1, 2}} := by
    intro e he
    have : e = {0, 1, 2} := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx; exact h3 x ((hG e he).2 x hx)
      · rw [(hG e he).1]; decide
    simp [this]
  have hG' : G = {{0, 1, 2}} := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_singleton]; exact hE)
  refine ⟨1, fun _ _ => rfl, (M3, 1), by simp, by rw [hG']; rfl, ?_⟩
  have : img 1 G = G := by unfold img; simp
  rw [this, hG']
  unfold Rel
  decide +kernel

