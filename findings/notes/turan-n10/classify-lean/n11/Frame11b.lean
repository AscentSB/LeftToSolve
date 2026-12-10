namespace OMA.H1C

/-! ### Counting bits and the branch-and-bound checker -/

def cntb (p : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => cntb p n + (if p n then 1 else 0)

def inCl (i j k x : ℕ) : Bool := x == i || x == j || x == k

def cnt3 (E i j k : ℕ) : ℕ :=
  (if E.testBit i then 0 else 1) + (if E.testBit j then 0 else 1) + (if E.testBit k then 0 else 1)

def leafOK (cls : List (ℕ × ℕ × ℕ)) (B N T Fs : ℕ) : ℕ → List ℕ → ℕ → Bool
  | E, [], acc => decide (cntb T.testBit N + acc + cntb (fun x => !E.testBit x) N ≤ B)
  | E, n :: r, acc =>
      let c := cls.getD n (0, 0, 0)
      decide (n < cls.length) && decide (c.1 < N) && decide (c.2.1 < N) && decide (c.2.2 < N) &&
      c.1 != c.2.1 && c.1 != c.2.2 && c.2.1 != c.2.2 &&
      !Fs.testBit c.1 && !Fs.testBit c.2.1 && !Fs.testBit c.2.2 &&
      (T.testBit c.1 || !E.testBit c.1) && (T.testBit c.2.1 || !E.testBit c.2.1) &&
      (T.testBit c.2.2 || !E.testBit c.2.2) &&
      decide (0 < cnt3 E c.1 c.2.1 c.2.2) &&
      leafOK cls B N T Fs (E ||| 2 ^ c.1 ||| 2 ^ c.2.1 ||| 2 ^ c.2.2) r
        (acc + cnt3 E c.1 c.2.1 c.2.2 - 1)

def leafAny (cls : List (ℕ × ℕ × ℕ)) (B N : ℕ) (S : List ℕ) (T Fs : ℕ) (pk : List ℕ) : Bool :=
  cls.any (fun c => T.testBit c.1 && T.testBit c.2.1 && T.testBit c.2.2) ||
  leafOK cls B N T Fs (T ||| Fs) pk 0 ||
  (S.contains T && decide (B + 1 ≤ cntb T.testBit N) &&
    leafOK cls (cntb T.testBit N) N T Fs (T ||| Fs) pk 0)

/-- The certificate is a token stream in preorder: `v + 1` (below 64) branches on pair `v`;
`64 + k, c1, ..., ck` is a leaf with the packing `c1, ..., ck` (clause numbers). -/
def chk (cls : List (ℕ × ℕ × ℕ)) (B N : ℕ) (S : List ℕ) : ℕ → List ℕ → ℕ → ℕ → Option (List ℕ)
  | 0, _, _, _ => none
  | _ + 1, [], _, _ => none
  | fuel + 1, t :: ts, T, Fs =>
    if 64 ≤ t then
      (if leafAny cls B N S T Fs (ts.take (t - 64)) then some (ts.drop (t - 64)) else none)
    else match chk cls B N S fuel ts (T ||| 2 ^ (t - 1)) Fs with
      | none => none
      | some r => chk cls B N S fuel r T (Fs ||| 2 ^ (t - 1))

/-- Tokens are stored 40 to a numeral, 7 bits each. -/
def dec : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, n => n % 128 :: dec k (n / 128)

def toks (l : List ℕ) : List ℕ := l.flatMap (dec 40)

lemma cntb_congr {p q : ℕ → Bool} {n : ℕ} (h : ∀ x < n, p x = q x) : cntb p n = cntb q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [cntb]
    rw [ih (fun x hx => h x (by omega)), h n (by omega)]

lemma cntb_mono {p q : ℕ → Bool} {n : ℕ} (h : ∀ x < n, p x = true → q x = true) :
    cntb p n ≤ cntb q n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    simp only [cntb]
    have := ih (fun x hx => h x (by omega))
    have hn := h n (by omega)
    cases hp : p n <;> cases hq : q n <;> simp_all <;> omega

lemma cntb_split (p q : ℕ → Bool) (n : ℕ) :
    cntb p n = cntb (fun x => p x && q x) n + cntb (fun x => p x && !q x) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [cntb]
    rw [ih]
    rcases Bool.eq_false_or_eq_true (p n) with hp | hp <;>
      rcases Bool.eq_false_or_eq_true (q n) with hq | hq <;> simp [hp, hq] <;> omega

lemma cntb_or_le (p q : ℕ → Bool) (n : ℕ) :
    cntb (fun x => p x || q x) n ≤ cntb p n + cntb q n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    simp only [cntb]
    rcases Bool.eq_false_or_eq_true (p n) with hp | hp <;>
      rcases Bool.eq_false_or_eq_true (q n) with hq | hq <;> simp [hp, hq] <;> omega

lemma cntb_lt {p q : ℕ → Bool} {n : ℕ} (h : ∃ x < n, p x = true ∧ q x = false) :
    cntb (fun x => p x && q x) n + 1 ≤ cntb p n := by
  induction n with
  | zero => obtain ⟨x, hx, _⟩ := h; omega
  | succ n ih =>
    simp only [cntb]
    obtain ⟨x, hx, hpx, hqx⟩ := h
    by_cases hxn : x = n
    · subst hxn
      have := cntb_mono (n := x) (p := fun y => p y && q y) (q := p) (fun y _ h => by simp_all)
      simp [hpx, hqx]
      omega
    · have := ih ⟨x, by omega, hpx, hqx⟩
      rcases Bool.eq_false_or_eq_true (p n) with hp | hp <;>
        rcases Bool.eq_false_or_eq_true (q n) with hq | hq <;> simp [hp, hq] <;> omega

lemma cntb_eq_of_le {f T : ℕ → Bool} {N : ℕ} (hsub : ∀ x < N, T x = true → f x = true)
    (hle : cntb f N ≤ cntb T N) : ∀ x < N, f x = T x := by
  induction N with
  | zero => intro x hx; omega
  | succ n ih =>
    have hm := cntb_mono (n := n) (p := T) (q := f) (fun x hx h => hsub x (by omega) h)
    have hn : f n = T n := by
      simp only [cntb] at hle
      have hs := hsub n (by omega)
      cases hT : T n <;> cases hf : f n <;> simp_all <;> omega
    have hle' : cntb f n ≤ cntb T n := by
      simp only [cntb, hn] at hle; omega
    intro x hx
    by_cases hxn : x = n
    · subst hxn; exact hn
    · exact ih (fun y hy h => hsub y (by omega) h) hle' x (by omega)

lemma cntb_eq_card (p : ℕ → Bool) (n : ℕ) :
    cntb p n = ((Finset.range n).filter (fun i => p i = true)).card := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cntb, ih, Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp)]
    · simp

lemma testBit_or_pow (E i x : ℕ) : (E ||| 2 ^ i).testBit x = (E.testBit x || x == i) := by
  rw [Nat.testBit_or, Nat.testBit_two_pow]
  congr 1
  by_cases h : x = i
  · subst h; simp
  · simp [h, Ne.symm h]

lemma cntb_one (i E n : ℕ) :
    cntb (fun x => (x == i) && !E.testBit x) n ≤ (if E.testBit i then 0 else 1) := by
  rw [cntb_eq_card]
  split_ifs with h
  · apply le_of_eq
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ hx
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hx
    rw [hx.1] at hx
    simp [h] at hx
  · calc _ ≤ ({i} : Finset ℕ).card := by
          apply Finset.card_le_card
          intro x hx
          simp only [Finset.mem_filter, Bool.and_eq_true, beq_iff_eq] at hx
          simp [hx.2.1]
      _ = 1 := by simp

lemma cntb_cnt3 (E i j k n : ℕ) :
    cntb (fun x => !E.testBit x && inCl i j k x) n ≤ cnt3 E i j k := by
  have h1 : cntb (fun x => !E.testBit x && inCl i j k x) n =
      cntb (fun x => ((x == i) && !E.testBit x || (x == j) && !E.testBit x) ||
        (x == k) && !E.testBit x) n := by
    apply cntb_congr; intro x _
    simp only [inCl]
    cases E.testBit x <;> simp
  rw [h1]
  refine (cntb_or_le _ _ _).trans ?_
  have := (cntb_or_le (fun x => (x == i) && !E.testBit x) (fun x => (x == j) && !E.testBit x) n)
  have := cntb_one i E n
  have := cntb_one j E n
  have := cntb_one k E n
  unfold cnt3
  omega

lemma getD_mem (cls : List (ℕ × ℕ × ℕ)) (n : ℕ) (h : n < cls.length) :
    cls.getD n (0, 0, 0) ∈ cls := by
  rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h

section Sound
variable (cls : List (ℕ × ℕ × ℕ)) (N : ℕ) (f : ℕ → Bool)
  (hcl : ∀ i j k, (i, j, k) ∈ cls → ¬ (f i = true ∧ f j = true ∧ f k = true))
include hcl

def Inv (T Fs : ℕ) : Prop := (∀ x, T.testBit x = true → f x = true) ∧
  (∀ x, Fs.testBit x = true → f x = false)

lemma leafOK_sound (B T Fs : ℕ) (hinv : Inv f T Fs) :
    ∀ (pk : List ℕ) (E acc : ℕ), leafOK cls B N T Fs E pk acc = true →
      cntb T.testBit N + acc + cntb (fun x => !E.testBit x && f x) N ≤ B := by
  intro pk
  induction pk with
  | nil =>
    intro E acc h
    simp only [leafOK, decide_eq_true_eq] at h
    have := cntb_mono (n := N) (p := fun x => !E.testBit x && f x) (q := fun x => !E.testBit x)
      (fun x _ h => by simp_all)
    omega
  | cons n r ih =>
    intro E acc h
    simp only [leafOK] at h
    generalize hc : cls.getD n (0, 0, 0) = c at h
    obtain ⟨i, j, k⟩ := c
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      Bool.or_eq_true, and_assoc, bne_iff_ne, ne_eq] at h
    obtain ⟨hn, hi, hj, hk, -, -, -, hFi, hFj, hFk, hTi, hTj, hTk, hpos, hrest⟩ := h
    have hmem' : (i, j, k) ∈ cls := hc ▸ getD_mem cls n hn
    have ih' := ih _ _ hrest
    have hsplit := cntb_split (fun x => !E.testBit x && f x) (fun x => inCl i j k x) N
    have heq : cntb (fun x => (!E.testBit x && f x) && !inCl i j k x) N =
        cntb (fun x => !(E ||| 2 ^ i ||| 2 ^ j ||| 2 ^ k).testBit x && f x) N := by
      apply cntb_congr
      intro x _
      simp only [testBit_or_pow, inCl]
      rcases Bool.eq_false_or_eq_true (E.testBit x) with h1 | h1 <;>
        rcases Bool.eq_false_or_eq_true (f x) with h2 | h2 <;> simp [h1, h2, Bool.or_assoc]
    have hwit : ∃ x < N, (!E.testBit x && inCl i j k x) = true ∧ f x = false := by
      have hn := hcl i j k hmem'
      have key : ∀ y, inCl i j k y = true → (T.testBit y = true ∨ E.testBit y = false) →
          Fs.testBit y = false → f y = false →
          (!E.testBit y && inCl i j k y) = true ∧ f y = false := by
        intro y hy hTy hFy hfy
        refine ⟨?_, hfy⟩
        rcases hTy with hTy | hEy
        · have := hinv.1 y hTy; simp_all
        · simp [hEy, hy]
      by_cases hfi : f i = true
      · by_cases hfj : f j = true
        · have hfk : f k = false := by
            cases h : f k
            · rfl
            · exact absurd ⟨hfi, hfj, h⟩ hn
          exact ⟨k, hk, key k (by simp [inCl]) hTk hFk hfk⟩
        · exact ⟨j, hj, key j (by simp [inCl]) hTj hFj (by simpa using hfj)⟩
      · exact ⟨i, hi, key i (by simp [inCl]) hTi hFi (by simpa using hfi)⟩
    have hlt := cntb_lt (n := N) (p := fun x => !E.testBit x && inCl i j k x) (q := f) hwit
    have hreord : cntb (fun x => (!E.testBit x && f x) && inCl i j k x) N =
        cntb (fun x => (!E.testBit x && inCl i j k x) && f x) N := by
      apply cntb_congr; intro x _
      rcases Bool.eq_false_or_eq_true (E.testBit x) with h1 | h1 <;>
        rcases Bool.eq_false_or_eq_true (f x) with h2 | h2 <;>
        rcases Bool.eq_false_or_eq_true (inCl i j k x) with h3 | h3 <;> simp [h1, h2, h3]
    have h3 := cntb_cnt3 E i j k N
    omega

lemma bnd_bound (B T Fs : ℕ) (pk : List ℕ) (hinv : Inv f T Fs)
    (h : leafOK cls B N T Fs (T ||| Fs) pk 0 = true) : cntb f N ≤ B := by
  have hl := leafOK_sound cls N f hcl B T Fs hinv pk (T ||| Fs) 0 h
  have h1 : cntb f N ≤ cntb (fun x => T.testBit x || (!(T ||| Fs).testBit x && f x)) N := by
    apply cntb_mono
    intro x _ hfx
    rw [Nat.testBit_or]
    cases hT : T.testBit x
    · cases hF : Fs.testBit x
      · simp [hfx]
      · have := hinv.2 x hF; simp_all
    · simp
  have h2 : cntb (fun x => T.testBit x || (!(T ||| Fs).testBit x && f x)) N ≤
      cntb T.testBit N + cntb (fun x => !(T ||| Fs).testBit x && f x) N :=
    cntb_or_le _ _ _
  omega

lemma leafAny_sound (B : ℕ) (S : List ℕ) (T Fs : ℕ) (pk : List ℕ) (hinv : Inv f T Fs)
    (h : leafAny cls B N S T Fs pk = true) (hB : B + 1 ≤ cntb f N) :
    ∃ s ∈ S, B + 1 ≤ cntb s.testBit N ∧ ∀ x < N, f x = s.testBit x := by
  simp only [leafAny, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with (h | h) | ⟨⟨hS, hc⟩, hl⟩
  · obtain ⟨c, hc, hT⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true] at hT
    exact absurd ⟨hinv.1 _ hT.1.1, hinv.1 _ hT.1.2, hinv.1 _ hT.2⟩ (hcl _ _ _ hc)
  · have := bnd_bound cls N f hcl B T Fs _ hinv h
    omega
  · have hb := bnd_bound cls N f hcl _ T Fs _ hinv hl
    exact ⟨T, List.elem_iff.mp hS, hc, cntb_eq_of_le (fun x _ h => hinv.1 x h) hb⟩

theorem chk_sound (B : ℕ) (S : List ℕ) : ∀ (fuel : ℕ) (ts : List ℕ) (T Fs : ℕ) (r : List ℕ),
    Inv f T Fs → chk cls B N S fuel ts T Fs = some r → B + 1 ≤ cntb f N →
    ∃ s ∈ S, B + 1 ≤ cntb s.testBit N ∧ ∀ x < N, f x = s.testBit x := by
  intro fuel
  induction fuel with
  | zero => intro ts T Fs r _ h; simp [chk] at h
  | succ fuel ih =>
    intro ts T Fs r hinv h hB
    cases ts with
    | nil => simp [chk] at h
    | cons t ts =>
      simp only [chk] at h
      split_ifs at h with ht hl
      · exact leafAny_sound cls N f hcl B S T Fs _ hinv hl hB
      · cases h1 : chk cls B N S fuel ts (T ||| 2 ^ (t - 1)) Fs with
        | none => simp [h1] at h
        | some r1 =>
          simp only [h1] at h
          cases hv : f (t - 1)
          · apply ih r1 T (Fs ||| 2 ^ (t - 1)) r _ h hB
            refine ⟨hinv.1, fun x hx => ?_⟩
            rw [testBit_or_pow] at hx
            rcases Bool.or_eq_true _ _ ▸ hx with hx | hx
            · exact hinv.2 x hx
            · simp at hx; subst hx; exact hv
          · apply ih ts (T ||| 2 ^ (t - 1)) Fs r1 _ h1 hB
            refine ⟨fun x hx => ?_, hinv.2⟩
            rw [testBit_or_pow] at hx
            rcases Bool.or_eq_true _ _ ▸ hx with hx | hx
            · exact hinv.1 x hx
            · simp at hx; subst hx; exact hv

end Sound

/-! ### Families of triples on `Fin 11` -/

def fv (k : ℕ) : Fin 11 := ⟨k % 11, Nat.mod_lt _ (by norm_num)⟩

lemma fv_val {k : ℕ} (hk : k < 11) : (fv k).val = k := Nat.mod_eq_of_lt hk

def code (a b c : Fin 11) : ℕ := a.val * 121 + b.val * 11 + c.val

/-- `M` lists the triples of `F`, every ordering of each, as bits `121a + 11b + c`. -/
def Rel (F : Finset (Finset (Fin 11))) (M : ℕ) : Prop :=
  ∀ a b c : Fin 11, a ≠ b → a ≠ c → b ≠ c →
    (({a, b, c} : Finset (Fin 11)) ∈ F ↔ M.testBit (code a b c) = true)

def Fam (m : ℕ) (G : Finset (Finset (Fin 11))) : Prop :=
  ∀ e ∈ G, e.card = 3 ∧ ∀ x ∈ e, x.val < m

def K4free (G : Finset (Finset (Fin 11))) : Prop :=
  ∀ K : Finset (Fin 11), K.card = 4 → ¬ K.powersetCard 3 ⊆ G

def img (σ : Equiv.Perm (Fin 11)) (G : Finset (Finset (Fin 11))) : Finset (Finset (Fin 11)) :=
  G.image (fun e => e.image σ)

/-- Pairs of `0, ..., 9` in colex order: the pairs inside `0, ..., m - 1` come first. -/
def PL : List (ℕ × ℕ) := [(0, 1), (0, 2), (1, 2), (0, 3), (1, 3), (2, 3), (0, 4), (1, 4), (2, 4), (3, 4), (0, 5), (1, 5),
  (2, 5), (3, 5), (4, 5), (0, 6), (1, 6), (2, 6), (3, 6), (4, 6), (5, 6), (0, 7), (1, 7), (2, 7),
  (3, 7), (4, 7), (5, 7), (6, 7), (0, 8), (1, 8), (2, 8), (3, 8), (4, 8), (5, 8), (6, 8), (7, 8),
  (0, 9), (1, 9), (2, 9), (3, 9), (4, 9), (5, 9), (6, 9), (7, 9), (8, 9)]

def PLf : List (Finset (Fin 11)) := PL.map (fun p => {fv p.1, fv p.2})

def pidx (x y : Fin 11) : ℕ := max x.val y.val * (max x.val y.val - 1) / 2 + min x.val y.val

lemma pidx_lt : ∀ m < 11, ∀ x y : Fin 11, x ≠ y → x.val < m → y.val < m →
    pidx x y < m * (m - 1) / 2 := by
  decide

lemma pidx_get : ∀ x y : Fin 11, x ≠ y → x.val < 10 → y.val < 10 →
    PLf.getD (pidx x y) ∅ = {x, y} := by
  decide

lemma pidx_idx : ∀ x y : Fin 11, x ≠ y → x.val < 10 → y.val < 10 →
    PLf.idxOf {x, y} = pidx x y := by
  decide

lemma pidx_spec (m : ℕ) (hm : m < 11) (x y : Fin 11) (hxy : x ≠ y) (hx : x.val < m)
    (hy : y.val < m) : pidx x y < m * (m - 1) / 2 ∧ PLf.getD (pidx x y) ∅ = {x, y} ∧
      PLf.idxOf {x, y} = pidx x y :=
  ⟨pidx_lt m hm x y hxy hx hy, pidx_get x y hxy (by omega) (by omega),
    pidx_idx x y hxy (by omega) (by omega)⟩

/-- The link of `m` read on pair number `p`. -/
def lk (m : ℕ) (F : Finset (Finset (Fin 11))) (p : ℕ) : Bool :=
  decide (insert (fv m) (PLf.getD p ∅) ∈ F)

lemma val_lt_of_ne {m : ℕ} (hm : m ≤ 10) {x : Fin 11} (h1 : x.val < m + 1) (h2 : x ≠ fv m) :
    x.val < m := by
  have : x.val ≠ m := fun h => h2 (Fin.ext (by rw [h, fv_val (by omega)]))
  omega

lemma link_card_le (m : ℕ) (hm : m ≤ 10) (F : Finset (Finset (Fin 11))) (hF : Fam (m + 1) F) :
    (F.filter (fun e => fv m ∈ e)).card ≤ cntb (lk m F) (m * (m - 1) / 2) := by
  rw [cntb_eq_card]
  have key : ∀ e ∈ F, fv m ∈ e → ∃ x y : Fin 11, x ≠ y ∧ x.val < m ∧ y.val < m ∧
      e.erase (fv m) = {x, y} := by
    intro e he hm'
    have hc : (e.erase (fv m)).card = 2 := by rw [Finset.card_erase_of_mem hm', (hF e he).1]
    obtain ⟨x, y, hxy, hs⟩ := Finset.card_eq_two.mp hc
    have hx : x ∈ e.erase (fv m) := by rw [hs]; simp
    have hy : y ∈ e.erase (fv m) := by rw [hs]; simp
    refine ⟨x, y, hxy, ?_, ?_, hs⟩
    · exact val_lt_of_ne hm ((hF e he).2 x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx)
    · exact val_lt_of_ne hm ((hF e he).2 y (Finset.mem_of_mem_erase hy)) (Finset.ne_of_mem_erase hy)
  apply Finset.card_le_card_of_injOn (fun e => PLf.idxOf (e.erase (fv m)))
  · intro e he
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at he
    obtain ⟨x, y, hxy, hx, hy, hs⟩ := key e he.1 he.2
    obtain ⟨h1, h2, h3⟩ := pidx_spec m (by omega) x y hxy hx hy
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq, hs, h3, lk,
      decide_eq_true_eq]
    refine ⟨h1, ?_⟩
    rw [h2, ← hs, Finset.insert_erase he.2]
    exact he.1
  · intro a ha b hb hab
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at ha hb
    obtain ⟨x, y, hxy, hx, hy, hs⟩ := key a ha.1 ha.2
    obtain ⟨x', y', hxy', hx', hy', hs'⟩ := key b hb.1 hb.2
    simp only [hs, hs', (pidx_spec m (by omega) x y hxy hx hy).2.2,
      (pidx_spec m (by omega) x' y' hxy' hx' hy').2.2] at hab
    have e1 := (pidx_spec m (by omega) x y hxy hx hy).2.1
    have e2 := (pidx_spec m (by omega) x' y' hxy' hx' hy').2.1
    rw [hab] at e1
    rw [← Finset.insert_erase ha.2, ← Finset.insert_erase hb.2, hs, hs', ← e1, e2]

/-- Membership of a triple in `C ∪ {x y m : xy in the link t}`, as a Boolean. -/
def memF (m M t : ℕ) (x y z : Fin 11) : Bool :=
  if x.val < m ∧ y.val < m ∧ z.val < m then M.testBit (code x y z)
  else if z.val = m ∧ x.val < m ∧ y.val < m then t.testBit (pidx x y)
  else if y.val = m ∧ x.val < m ∧ z.val < m then t.testBit (pidx x z)
  else if x.val = m ∧ y.val < m ∧ z.val < m then t.testBit (pidx y z)
  else false

lemma memF_correct (m : ℕ) (hm : m ≤ 10) (F : Finset (Finset (Fin 11))) (hF : Fam (m + 1) F)
    (M t : ℕ) (hR : Rel (F.filter (fun e => fv m ∉ e)) M)
    (ht : ∀ p < m * (m - 1) / 2, lk m F p = t.testBit p)
    (x y z : Fin 11) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (({x, y, z} : Finset (Fin 11)) ∈ F ↔ memF m M t x y z = true) := by
  have hfm : (fv m).val = m := fv_val (by omega)
  have hx' : x.val ≠ y.val := fun h => hxy (Fin.ext h)
  have hx'' : x.val ≠ z.val := fun h => hxz (Fin.ext h)
  have hy' : y.val ≠ z.val := fun h => hyz (Fin.ext h)
  have link : ∀ u v w : Fin 11, u ≠ v → u.val < m → v.val < m → w.val = m →
      (insert w ({u, v} : Finset (Fin 11)) ∈ F ↔ t.testBit (pidx u v) = true) := by
    intro u v w huv hu hv hw
    have hwm : w = fv m := Fin.ext (by rw [hw, hfm])
    obtain ⟨h1, h2, _⟩ := pidx_spec m (by omega) u v huv hu hv
    rw [← ht _ h1]
    simp only [lk, h2, hwm, decide_eq_true_eq]
  unfold memF
  split_ifs with h1 h2 h3 h4
  · rw [← hR x y z hxy hxz hyz, Finset.mem_filter]
    constructor
    · intro h
      refine ⟨h, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨?_, ?_, ?_⟩ <;> intro h' <;> have := congrArg Fin.val h' <;> omega
    · exact fun h => h.1
  · have : ({x, y, z} : Finset (Fin 11)) = insert z {x, y} := by
      ext a; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [this]; exact link x y z hxy h2.2.1 h2.2.2 h2.1
  · have : ({x, y, z} : Finset (Fin 11)) = insert y {x, z} := by
      ext a; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [this]; exact link x z y hxz h3.2.1 h3.2.2 h3.1
  · exact link y z x hyz h4.2.1 h4.2.2 h4.1
  · simp only [iff_false]
    intro hin
    have hxm := (hF _ hin).2 x (by simp)
    have hym := (hF _ hin).2 y (by simp)
    have hzm := (hF _ hin).2 z (by simp)
    omega

/-- Relabelling: `σ` from its list of values, with its inverse list. -/
def permB (σl ρl : List ℕ) : Bool :=
  decide (∀ x : Fin 11, fv (ρl.getD (fv (σl.getD x.val 0)).val 0) = x ∧
    fv (σl.getD (fv (ρl.getD x.val 0)).val 0) = x)

def mkPerm (σl ρl : List ℕ) (h : permB σl ρl = true) : Equiv.Perm (Fin 11) where
  toFun x := fv (σl.getD x.val 0)
  invFun x := fv (ρl.getD x.val 0)
  left_inv x := ((of_decide_eq_true h) x).1
  right_inv x := ((of_decide_eq_true h) x).2

/-- One solution leaf: link mask, relabelling, its inverse, the class and its size. -/
def solB (m M cM N : ℕ) (Ms' : List (ℕ × ℕ)) (s : ℕ × List ℕ × List ℕ × ℕ × ℕ) : Bool :=
  permB s.2.1 s.2.2.1 &&
  decide (∀ x : Fin 11, m + 1 ≤ x.val → fv (s.2.1.getD x.val 0) = x) &&
  Ms'.contains (s.2.2.2.1, s.2.2.2.2) &&
  decide (s.2.2.2.2 = cM + cntb s.1.testBit N) &&
  decide (∀ a b c : Fin 11, a ≠ b → a ≠ c → b ≠ c →
    memF m M s.1 (fv (s.2.2.1.getD a.val 0)) (fv (s.2.2.1.getD b.val 0))
      (fv (s.2.2.1.getD c.val 0)) = s.2.2.2.1.testBit (code a b c))

end OMA.H1C
