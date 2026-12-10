
/-! ### Relabelling -/

lemma img_inj (σ : Equiv.Perm (Fin 10)) :
    Function.Injective (fun e : Finset (Fin 10) => e.image σ) := by
  intro a b h
  have := congrArg (fun e : Finset (Fin 10) => e.image σ.symm) h
  simpa [Finset.image_image] using this

lemma mem_img (σ : Equiv.Perm (Fin 10)) (F : Finset (Finset (Fin 10))) (e : Finset (Fin 10)) :
    e ∈ img σ F ↔ e.image σ.symm ∈ F := by
  unfold img
  rw [Finset.mem_image]
  constructor
  · rintro ⟨d, hd, rfl⟩
    simpa [Finset.image_image] using hd
  · intro h
    exact ⟨_, h, by simp [Finset.image_image]⟩

lemma card_img (σ : Equiv.Perm (Fin 10)) (F : Finset (Finset (Fin 10))) :
    (img σ F).card = F.card :=
  Finset.card_image_of_injective _ (img_inj σ)

lemma img_img (σ τ : Equiv.Perm (Fin 10)) (F : Finset (Finset (Fin 10))) :
    img σ (img τ F) = img (σ * τ) F := by
  unfold img
  rw [Finset.image_image]
  congr 1
  funext e
  simp [Finset.image_image, Function.comp_def, Equiv.Perm.coe_mul]

lemma free_img (σ : Equiv.Perm (Fin 10)) (F : Finset (Finset (Fin 10))) (hfree : K4free F) :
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

lemma mem_image_symm (σ : Equiv.Perm (Fin 10)) (w : Fin 10) (d : Finset (Fin 10)) :
    σ.symm w ∈ d.image σ.symm ↔ w ∈ d := by
  simp

lemma filter_mem_img (σ : Equiv.Perm (Fin 10)) (F : Finset (Finset (Fin 10))) (w : Fin 10) :
    (img σ F).filter (fun e => w ∈ e) = img σ (F.filter (fun e => σ.symm w ∈ e)) := by
  ext d
  simp only [Finset.mem_filter, mem_img, mem_image_symm]

lemma filter_nmem_img (σ : Equiv.Perm (Fin 10)) (F : Finset (Finset (Fin 10))) (w : Fin 10) :
    (img σ F).filter (fun e => w ∉ e) = img σ (F.filter (fun e => σ.symm w ∉ e)) := by
  ext d
  simp only [Finset.mem_filter, mem_img, mem_image_symm]

lemma fam_img (σ : Equiv.Perm (Fin 10)) (k : ℕ) (hσ : ∀ x : Fin 10, x.val < k → (σ x).val < k)
    (F : Finset (Finset (Fin 10))) (hF : Fam k F) : Fam k (img σ F) := by
  intro e he
  unfold img at he
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
  refine ⟨by rw [Finset.card_image_of_injective _ σ.injective, (hF d hd).1], ?_⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  exact hσ y ((hF d hd).2 y hy)

lemma fix_lt (σ : Equiv.Perm (Fin 10)) (k : ℕ) (h : ∀ x : Fin 10, k ≤ x.val → σ x = x)
    (x : Fin 10) (hx : x.val < k) : (σ x).val < k := by
  by_contra hc
  push Not at hc
  have h1 := h (σ x) hc
  have h2 := σ.injective h1
  rw [h2] at hc
  omega

lemma swap_lt (v w : Fin 10) (k : ℕ) (hv : v.val < k) (hw : w.val < k) (x : Fin 10)
    (hx : x.val < k) : (Equiv.swap v w x).val < k := by
  rw [Equiv.swap_apply_def]
  split_ifs <;> assumption

lemma exists_low (m : ℕ) (hm : m ≤ 9) (G : Finset (Finset (Fin 10))) (hG : Fam (m + 1) G) :
    ∃ v : Fin 10, v.val < m + 1 ∧ (m + 1) * (G.filter (fun e => v ∈ e)).card ≤ 3 * G.card := by
  set S := (Finset.univ : Finset (Fin 10)).filter (fun x => x.val < m + 1) with hSdef
  have hS : S.card = m + 1 := by
    have : ∀ k ≤ 10, ((Finset.univ : Finset (Fin 10)).filter (fun x => x.val < k)).card = k := by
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

def TabB (m M : ℕ) (q : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) : Bool :=
  decide (q.1.1 < q.1.2.1 ∧ q.1.2.1 < q.1.2.2 ∧ q.1.2.2 < m ∧
    M.testBit (code (fv q.1.1) (fv q.1.2.1) (fv q.1.2.2)) = true ∧
    PLf.getD q.2.1 ∅ = {fv q.1.1, fv q.1.2.1} ∧ PLf.getD q.2.2.1 ∅ = {fv q.1.1, fv q.1.2.2} ∧
    PLf.getD q.2.2.2 ∅ = {fv q.1.2.1, fv q.1.2.2})

lemma k4sub : ∀ a b c d : Fin 10, a < b → b < c → c < d →
    ({a, b, c, d} : Finset (Fin 10)).card = 4 ∧
    ({a, b, c, d} : Finset (Fin 10)).powersetCard 3 ⊆
      {{a, b, c}, insert d {a, b}, insert d {a, c}, insert d {b, c}} := by
  decide +kernel

def LinkP (m d M : ℕ) (Ms' : List ℕ) : Prop :=
  ∀ F : Finset (Finset (Fin 10)), Fam (m + 1) F → K4free F →
    Rel (F.filter (fun e => fv m ∉ e)) M → d ≤ (F.filter (fun e => fv m ∈ e)).card →
    (F.filter (fun e => fv m ∈ e)).card = d ∧ ∃ σ : Equiv.Perm (Fin 10),
      (∀ x : Fin 10, m + 1 ≤ x.val → σ x = x) ∧ ∃ M' ∈ Ms', Rel (img σ F) M'

theorem link_step (m : ℕ) (hm : m ≤ 9) (B M : ℕ) (Ms' : List ℕ)
    (ctab : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))) (cert : Cert)
    (tab : List (ℕ × List ℕ × List ℕ × ℕ))
    (hcert : check (ctab.map Prod.snd) B (m * (m - 1) / 2) (tab.map (·.1)) 0 0 cert = true)
    (htab : ctab.all (TabB m M) = true)
    (hsol : tab.all (solB m M Ms') = true) : LinkP m (B + 1) M Ms' := by
  intro F hF hfree hR hcard
  have hfm : (fv m).val = m := fv_val (by omega)
  have hcl : ∀ i j k, (i, j, k) ∈ ctab.map Prod.snd →
      ¬ (lk m F i = true ∧ lk m F j = true ∧ lk m F k = true) := by
    intro i j k hmem ⟨hi, hj, hk⟩
    obtain ⟨⟨⟨a, b, d⟩, ⟨i', j', k'⟩⟩, hq, hqe⟩ := List.mem_map.mp hmem
    simp only [Prod.mk.injEq] at hqe
    obtain ⟨rfl, rfl, rfl⟩ := hqe
    have ht := List.all_eq_true.mp htab _ hq
    simp only [TabB, decide_eq_true_eq] at ht
    obtain ⟨hab, hbd, hdm, hM, h1, h2, h3⟩ := ht
    have ha : (fv a).val = a := fv_val (by omega)
    have hb : (fv b).val = b := fv_val (by omega)
    have hd : (fv d).val = d := fv_val (by omega)
    have hne : ∀ u v : Fin 10, u.val ≠ v.val → u ≠ v := fun u v h e => h (congrArg Fin.val e)
    have habd : ({fv a, fv b, fv d} : Finset (Fin 10)) ∈ F := by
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
  have hinv : Inv (lk m F) 0 0 := ⟨by simp, by simp⟩
  have hlow : B + 1 ≤ cntb (lk m F) (m * (m - 1) / 2) := hcard.trans (link_card_le m hm F hF)
  obtain ⟨t, htS, htc, hteq⟩ :=
    check_sound _ (m * (m - 1) / 2) (lk m F) hcl B _ cert 0 0 hinv hcert hlow
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp htS
  have hsB := List.all_eq_true.mp hsol s hs
  simp only [solB, Bool.and_eq_true, decide_eq_true_eq] at hsB
  obtain ⟨⟨⟨hp, hfix⟩, hM'⟩, hiso⟩ := hsB
  set σ := mkPerm s.2.1 s.2.2.1 hp with hσ
  refine ⟨?_, σ, hfix, s.2.2.2, List.elem_iff.mp hM', ?_⟩
  · apply le_antisymm _ hcard
    rw [← htc, ← cntb_congr hteq]
    exact link_card_le m hm F hF
  · intro a b c hab hac hbc
    rw [mem_img]
    have himg : ({a, b, c} : Finset (Fin 10)).image σ.symm = {σ.symm a, σ.symm b, σ.symm c} := by
      simp [Finset.image_insert, Finset.image_singleton]
    rw [himg]
    have hi := hiso a b c hab hac hbc
    change memF m M s.1 (σ.symm a) (σ.symm b) (σ.symm c) = _ at hi
    rw [memF_correct m hm F hF M s.1 hR hteq (σ.symm a) (σ.symm b) (σ.symm c)
      (fun h => hab (σ.symm.injective h)) (fun h => hac (σ.symm.injective h))
      (fun h => hbc (σ.symm.injective h)), hi]

def P (m E : ℕ) (Ms : List ℕ) : Prop :=
  ∀ G : Finset (Finset (Fin 10)), Fam m G → K4free G → E ≤ G.card →
    G.card = E ∧ ∃ σ : Equiv.Perm (Fin 10), (∀ x : Fin 10, m ≤ x.val → σ x = x) ∧
      ∃ M ∈ Ms, Rel (img σ G) M

theorem step (m E d : ℕ) (Ms Ms' : List ℕ) (hm : m ≤ 9)
    (harith : ∀ g k, (m + 1) * k ≤ 3 * g → E + d ≤ g → E + k ≤ g)
    (hlink : ∀ M ∈ Ms, LinkP m d M Ms') (hP : P m E Ms) : P (m + 1) (E + d) Ms' := by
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
  obtain ⟨hGmc, σ, hσ, M, hM, hR⟩ := hP Gm hGmF hfreem hEm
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
  have hin : ((img σ (img τ G)).filter (fun e => fv m ∈ e)).card =
      ((img τ G).filter (fun e => fv m ∈ e)).card := by
    rw [filter_mem_img, card_img, hσs]
  have hdl : d ≤ ((img σ (img τ G)).filter (fun e => fv m ∈ e)).card := by omega
  obtain ⟨hc, σ', hσ', M', hM', hR'⟩ :=
    hlink M hM _ hG2 hfree2 (by rw [hout]; exact hR) hdl
  refine ⟨by omega, σ' * σ * τ, ?_, M', hM', ?_⟩
  · intro x hx
    simp only [Equiv.Perm.coe_mul, Function.comp_apply]
    have hxv : x ≠ v := by rintro rfl; omega
    have hxm : x ≠ fv m := by rintro rfl; omega
    rw [hτ, Equiv.swap_apply_of_ne_of_ne hxv hxm, hσ x (by omega), hσ' x hx]
  · rw [← img_img, ← img_img]
    exact hR'

/-! ### Base and final bridge -/

def M3 : ℕ := 2 ^ 12 + 2 ^ 21 + 2 ^ 102 + 2 ^ 120 + 2 ^ 201 + 2 ^ 210

theorem base : P 3 1 [M3] := by
  intro G hG _ hE
  have h3 : ∀ x : Fin 10, x.val < 3 → x ∈ ({0, 1, 2} : Finset (Fin 10)) := by decide
  have hsub : G ⊆ {{0, 1, 2}} := by
    intro e he
    have : e = {0, 1, 2} := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx; exact h3 x ((hG e he).2 x hx)
      · rw [(hG e he).1]; decide
    simp [this]
  have hG' : G = {{0, 1, 2}} := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_singleton]; exact hE)
  refine ⟨by rw [hG']; rfl, 1, fun _ _ => rfl, M3, by simp, ?_⟩
  have : img 1 G = G := by unfold img; simp
  rw [this, hG']
  unfold Rel
  decide +kernel

lemma rel_unique (A B : Finset (Finset (Fin 10))) (M : ℕ) (hA : ∀ e ∈ A, e.card = 3)
    (hB : ∀ e ∈ B, e.card = 3) (hRA : Rel A M) (hRB : Rel B M) : A = B := by
  ext e
  constructor
  · intro he
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp (hA e he)
    exact (hRB a b c hab hac hbc).mpr ((hRA a b c hab hac hbc).mp he)
  · intro he
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp (hB e he)
    exact (hRA a b c hab hac hbc).mpr ((hRB a b c hab hac hbc).mp he)
