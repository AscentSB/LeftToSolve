import Mathlib

namespace LinkCert

def cntb (p : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => cntb p n + (if p n then 1 else 0)

inductive Cert where
  | bad (i j k : ℕ)
  | bnd (pk : List (ℕ × ℕ × ℕ))
  | br (v : ℕ) (a b : Cert)

def inCl (i j k x : ℕ) : Bool := x == i || x == j || x == k

def leafOK (cls : List (ℕ × ℕ × ℕ)) (B T Fs : ℕ) : ℕ → List (ℕ × ℕ × ℕ) → ℕ → Bool
  | E, [], acc => decide (cntb T.testBit 36 + acc + cntb (fun x => !E.testBit x) 36 ≤ B)
  | E, (i, j, k) :: r, acc =>
      cls.contains (i, j, k) && decide (i < 36) && decide (j < 36) && decide (k < 36) &&
      !Fs.testBit i && !Fs.testBit j && !Fs.testBit k &&
      (T.testBit i || !E.testBit i) && (T.testBit j || !E.testBit j) &&
      (T.testBit k || !E.testBit k) &&
      decide (0 < cntb (fun x => !E.testBit x && inCl i j k x) 36) &&
      leafOK cls B T Fs (E ||| 2 ^ i ||| 2 ^ j ||| 2 ^ k) r
        (acc + cntb (fun x => !E.testBit x && inCl i j k x) 36 - 1)

def check (cls : List (ℕ × ℕ × ℕ)) (B : ℕ) : ℕ → ℕ → Cert → Bool
  | T, _, .bad i j k => cls.contains (i, j, k) && T.testBit i && T.testBit j && T.testBit k
  | T, Fs, .bnd pk => leafOK cls B T Fs (T ||| Fs) pk 0
  | T, Fs, .br v a b => check cls B (T ||| 2 ^ v) Fs a && check cls B T (Fs ||| 2 ^ v) b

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

lemma cntb_le (p : ℕ → Bool) (n : ℕ) : cntb p n ≤ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => simp only [cntb]; split <;> omega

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

lemma testBit_or_pow (E i x : ℕ) : (E ||| 2 ^ i).testBit x = (E.testBit x || x == i) := by
  rw [Nat.testBit_or, Nat.testBit_two_pow]
  congr 1
  by_cases h : x = i
  · subst h; simp
  · simp [h, Ne.symm h]

section Sound
variable (cls : List (ℕ × ℕ × ℕ)) (B : ℕ) (f : ℕ → Bool)
  (hcl : ∀ i j k, (i, j, k) ∈ cls → ¬ (f i = true ∧ f j = true ∧ f k = true))
include hcl

def Inv (T Fs : ℕ) : Prop := (∀ x, T.testBit x = true → f x = true) ∧
  (∀ x, Fs.testBit x = true → f x = false)

lemma leafOK_sound (T Fs : ℕ) (hinv : Inv f T Fs) :
    ∀ (pk : List (ℕ × ℕ × ℕ)) (E acc : ℕ), leafOK cls B T Fs E pk acc = true →
      cntb T.testBit 36 + acc + cntb (fun x => !E.testBit x && f x) 36 ≤ B := by
  intro pk
  induction pk with
  | nil =>
    intro E acc h
    simp only [leafOK, decide_eq_true_eq] at h
    have := cntb_mono (n := 36) (p := fun x => !E.testBit x && f x) (q := fun x => !E.testBit x)
      (fun x _ h => by simp_all)
    omega
  | cons c r ih =>
    obtain ⟨i, j, k⟩ := c
    intro E acc h
    simp only [leafOK, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      Bool.or_eq_true, and_assoc] at h
    obtain ⟨hmem, hi, hj, hk, hFi, hFj, hFk, hTi, hTj, hTk, hpos, hrest⟩ := h
    have hmem' : (i, j, k) ∈ cls := List.elem_iff.mp hmem
    set m := cntb (fun x => !E.testBit x && inCl i j k x) 36 with hm
    have ih' := ih _ _ hrest
    -- split the free count along the clause
    have hsplit := cntb_split (fun x => !E.testBit x && f x) (fun x => inCl i j k x) 36
    have heq : cntb (fun x => (!E.testBit x && f x) && !inCl i j k x) 36 =
        cntb (fun x => !(E ||| 2 ^ i ||| 2 ^ j ||| 2 ^ k).testBit x && f x) 36 := by
      apply cntb_congr
      intro x _
      simp only [testBit_or_pow, inCl]
      rcases Bool.eq_false_or_eq_true (E.testBit x) with h1 | h1 <;>
        rcases Bool.eq_false_or_eq_true (f x) with h2 | h2 <;> simp [h1, h2, Bool.or_assoc]
    have hwit : ∃ x < 36, (!E.testBit x && inCl i j k x) = true ∧ f x = false := by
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
    have hlt := cntb_lt (n := 36) (p := fun x => !E.testBit x && inCl i j k x) (q := f) hwit
    have hreord : cntb (fun x => (!E.testBit x && f x) && inCl i j k x) 36 =
        cntb (fun x => (!E.testBit x && inCl i j k x) && f x) 36 := by
      apply cntb_congr; intro x _
      rcases Bool.eq_false_or_eq_true (E.testBit x) with h1 | h1 <;>
        rcases Bool.eq_false_or_eq_true (f x) with h2 | h2 <;>
        rcases Bool.eq_false_or_eq_true (inCl i j k x) with h3 | h3 <;> simp [h1, h2, h3]
    omega

theorem check_sound : ∀ (c : Cert) (T Fs : ℕ), Inv f T Fs → check cls B T Fs c = true →
    cntb f 36 ≤ B := by
  intro c
  induction c with
  | bad i j k =>
    intro T Fs hinv h
    simp only [check, Bool.and_eq_true] at h
    obtain ⟨⟨⟨hmem, hi⟩, hj⟩, hk⟩ := h
    exact absurd ⟨hinv.1 i hi, hinv.1 j hj, hinv.1 k hk⟩ (hcl i j k (List.elem_iff.mp hmem))
  | bnd pk =>
    intro T Fs hinv h
    simp only [check] at h
    have hl := leafOK_sound cls B f hcl T Fs hinv pk (T ||| Fs) 0 h
    have h1 : cntb f 36 ≤ cntb (fun x => T.testBit x || (!(T ||| Fs).testBit x && f x)) 36 := by
      apply cntb_mono
      intro x _ hfx
      rw [Nat.testBit_or]
      cases hT : T.testBit x
      · cases hF : Fs.testBit x
        · simp [hfx]
        · have := hinv.2 x hF; simp_all
      · simp
    have h2 : cntb (fun x => T.testBit x || (!(T ||| Fs).testBit x && f x)) 36 ≤
        cntb T.testBit 36 + cntb (fun x => !(T ||| Fs).testBit x && f x) 36 :=
      cntb_or_le _ _ _
    omega
  | br v a b iha ihb =>
    intro T Fs hinv h
    simp only [check, Bool.and_eq_true] at h
    cases hv : f v
    · apply ihb T (Fs ||| 2 ^ v) _ h.2
      refine ⟨hinv.1, fun x hx => ?_⟩
      rw [testBit_or_pow] at hx
      rcases Bool.or_eq_true _ _ ▸ hx with hx | hx
      · exact hinv.2 x hx
      · simp at hx; subst hx; exact hv
    · apply iha (T ||| 2 ^ v) Fs _ h.1
      refine ⟨fun x hx => ?_, hinv.2⟩
      rw [testBit_or_pow] at hx
      rcases Bool.or_eq_true _ _ ▸ hx with hx | hx
      · exact hinv.1 x hx
      · simp at hx; subst hx; exact hv

end Sound
end LinkCert
