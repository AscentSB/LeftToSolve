import Mathlib

open Finset

namespace FlowH1

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

def deg (tail head : E → V) (S : Finset E) (v : V) : ℕ :=
  (S.filter (fun e => head e = v ∨ tail e = v)).card

lemma same_side {tail head : E → V} {side : V → Bool}
    (hs : ∀ e, side (tail e) ≠ side (head e)) {e : E} {u v : V}
    (hu : head e = u ∨ tail e = u) (hv : head e = v ∨ tail e = v)
    (huv : side u = side v) : u = v := by
  have := hs e
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · rfl
  · exact absurd huv.symm this
  · exact absurd huv this
  · rfl

lemma count_side {tail head : E → V} {side : V → Bool}
    (hs : ∀ e, side (tail e) ≠ side (head e)) (S : Finset E) (m : ℕ)
    (hS : ∀ v, deg tail head S v = m) (s : Finset V) (b : Bool) (hb : ∀ v ∈ s, side v = b) :
    (s.biUnion (fun v => S.filter (fun e => head e = v ∨ tail e = v))).card = m * s.card := by
  rw [card_biUnion]
  · have h := hS
    simp only [deg] at h
    rw [sum_congr rfl (fun v _ => h v)]
    simp [mul_comm]
  · intro u hu v hv huv
    rw [Function.onFun, disjoint_left]
    intro e he he'
    simp only [mem_filter] at he he'
    exact huv (same_side hs he.2 he'.2 (by rw [hb u hu, hb v hv]))

lemma cover_side {tail head : E → V} {side : V → Bool}
    (hs : ∀ e, side (tail e) ≠ side (head e)) (S : Finset E) (b : Bool) :
    ((univ.filter (fun v => side v = b)).biUnion
      (fun v => S.filter (fun e => head e = v ∨ tail e = v))) = S := by
  ext e
  simp only [mem_biUnion, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨_, _, he, _⟩
    exact he
  · intro he
    by_cases h : side (head e) = b
    · exact ⟨head e, h, he, Or.inl rfl⟩
    · refine ⟨tail e, ?_, he, Or.inr rfl⟩
      have := hs e
      cases hb : b <;> cases ht : side (tail e) <;> cases hh : side (head e) <;> simp_all

lemma exists_perfect {tail head : E → V} {side : V → Bool}
    (hs : ∀ e, side (tail e) ≠ side (head e)) (S : Finset E) (m : ℕ)
    (hS : ∀ v, deg tail head S v = m + 1) :
    ∃ M ⊆ S, ∀ v, deg tail head M v = 1 := by
  classical
  let other : V → E → V := fun a e => if head e = a then tail e else head e
  have hother : ∀ a e, (head e = a ∨ tail e = a) →
      (head e = other a e ∨ tail e = other a e) := by
    intro a e _
    simp only [other]
    split_ifs <;> simp
  have hother_side : ∀ a e, (head e = a ∨ tail e = a) → side (other a e) ≠ side a := by
    intro a e h
    have := hs e
    simp only [other]
    split_ifs with h1
    · rw [← h1]; exact this
    · rcases h with h | h
      · exact absurd h h1
      · rw [← h]; exact this.symm
  have hendpts : ∀ a e v, (head e = a ∨ tail e = a) → (head e = v ∨ tail e = v) →
      v = a ∨ v = other a e := by
    intro a e v ha hv
    simp only [other]
    split_ifs with h1
    · rcases hv with hv | hv
      · left; rw [← hv, h1]
      · right; rw [hv]
    · rcases ha with ha | ha
      · exact absurd ha h1
      · rcases hv with hv | hv
        · right; rw [hv]
        · left; rw [← hv, ha]
  let A := {v : V // side v = true}
  let t : A → Finset V := fun a =>
    (S.filter (fun e => head e = a.1 ∨ tail e = a.1)).image (other a.1)
  have hdeg : ∀ s : Finset V, ∑ v ∈ s, (S.filter (fun e => head e = v ∨ tail e = v)).card
      = (m + 1) * s.card := by
    intro s
    have h := hS
    simp only [deg] at h
    rw [sum_congr rfl (fun v _ => h v)]
    simp [mul_comm]
  have hall : ∀ s : Finset A, s.card ≤ (s.biUnion t).card := by
    intro s
    set N := s.biUnion t
    have h1 : (s.map (Function.Embedding.subtype _)).biUnion
        (fun v => S.filter (fun e => head e = v ∨ tail e = v)) ⊆
        N.biUnion (fun v => S.filter (fun e => head e = v ∨ tail e = v)) := by
      intro e he
      simp only [mem_biUnion, mem_map, mem_filter, Function.Embedding.coe_subtype] at he
      obtain ⟨_, ⟨a, ha, rfl⟩, heS, hea⟩ := he
      refine mem_biUnion.2 ⟨other a.1 e, ?_, mem_filter.2 ⟨heS, hother _ _ hea⟩⟩
      exact mem_biUnion.2 ⟨a, ha, mem_image.2 ⟨e, mem_filter.2 ⟨heS, hea⟩, rfl⟩⟩
    have h2 := card_le_card h1
    rw [count_side hs S (m + 1) hS _ true (by
      intro v hv
      obtain ⟨a, _, rfl⟩ := mem_map.1 hv
      exact a.2), card_map] at h2
    have h3 := h2.trans (card_biUnion_le (s := N)
      (t := fun v => S.filter (fun e => head e = v ∨ tail e = v)))
    rw [hdeg] at h3
    exact Nat.le_of_mul_le_mul_left h3 (Nat.succ_pos m)
  obtain ⟨f, hf, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hall
  have hex : ∀ a : A, ∃ e, e ∈ S ∧ (head e = a.1 ∨ tail e = a.1) ∧ other a.1 e = f a := by
    intro a
    have := hft a
    simp only [t, mem_image, mem_filter] at this
    obtain ⟨e, ⟨heS, hea⟩, hfe⟩ := this
    exact ⟨e, heS, hea, hfe⟩
  choose g hgS hginc hgf using hex
  have hfside : ∀ a : A, side (f a) = false := by
    intro a
    have := hother_side a.1 (g a) (hginc a)
    rw [hgf a, a.2] at this
    simpa using this
  -- f is a bijection onto the false side
  let B := {v : V // side v = false}
  let f' : A → B := fun a => ⟨f a, hfside a⟩
  have hf' : Function.Injective f' := by
    intro a b hab
    apply hf
    simpa [f'] using congrArg Subtype.val hab
  have hcardAB : Fintype.card A = Fintype.card B := by
    have hA := count_side hs S (m + 1) hS (univ.filter (fun v => side v = true)) true
      (by intro v hv; simpa using hv)
    have hB := count_side hs S (m + 1) hS (univ.filter (fun v => side v = false)) false
      (by intro v hv; simpa using hv)
    rw [cover_side hs] at hA hB
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos m) (hA.symm.trans hB)
  have hbij : Function.Bijective f' :=
    (Fintype.bijective_iff_injective_and_card f').2 ⟨hf', hcardAB⟩
  refine ⟨univ.image g, ?_, ?_⟩
  · intro e he
    obtain ⟨a, _, rfl⟩ := mem_image.1 he
    exact hgS a
  · intro v
    unfold deg
    rw [card_eq_one]
    by_cases hv : side v = true
    · refine ⟨g ⟨v, hv⟩, ?_⟩
      ext e
      simp only [mem_filter, mem_image, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨⟨a, rfl⟩, hev⟩
        have : a.1 = v := same_side hs (hginc a) hev (by rw [a.2, hv])
        have ha : a = ⟨v, hv⟩ := Subtype.ext this
        rw [ha]
      · rintro rfl
        exact ⟨⟨_, rfl⟩, hginc _⟩
    · have hv' : side v = false := by simpa using hv
      obtain ⟨a, ha⟩ := hbij.2 ⟨v, hv'⟩
      have hfa : f a = v := congrArg Subtype.val ha
      refine ⟨g a, ?_⟩
      ext e
      simp only [mem_filter, mem_image, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨⟨b, rfl⟩, hev⟩
        rcases hendpts b.1 (g b) v (hginc b) hev with h | h
        · exact absurd (h ▸ b.2) (by rw [hv']; simp)
        · rw [hgf b] at h
          have : b = a := hf (h.symm.trans hfa.symm)
          rw [this]
      · rintro rfl
        refine ⟨⟨a, rfl⟩, ?_⟩
        have := hother (a.1) (g a) (hginc a)
        rwa [hgf a, hfa] at this

lemma deg_sdiff {tail head : E → V} (M S : Finset E) (hMS : M ⊆ S) (v : V) :
    deg tail head (S \ M) v = deg tail head S v - deg tail head M v := by
  unfold deg
  have : (S \ M).filter (fun e => head e = v ∨ tail e = v) =
      S.filter (fun e => head e = v ∨ tail e = v) \ M.filter (fun e => head e = v ∨ tail e = v) := by
    ext e
    simp only [mem_filter, mem_sdiff]
    tauto
  rw [this, card_sdiff_of_subset (filter_subset_filter _ hMS)]

lemma exists_coloring {tail head : E → V} {side : V → Bool}
    (hs : ∀ e, side (tail e) ≠ side (head e)) (m : ℕ) :
    ∀ S : Finset E, (∀ v, deg tail head S v = m) →
      ∃ c : E → ℕ, (∀ e ∈ S, c e < m) ∧
        ∀ v, ∀ i < m, deg tail head (S.filter (fun e => c e = i)) v = 1 := by
  induction m with
  | zero =>
    intro S hS
    exact ⟨fun _ => 0, fun e he => absurd (hS (head e)) (by
      unfold deg
      exact (card_pos.2 ⟨e, mem_filter.2 ⟨he, Or.inl rfl⟩⟩).ne'),
      fun v i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ m ih =>
    intro S hS
    obtain ⟨M, hMS, hM⟩ := exists_perfect hs S m hS
    obtain ⟨c', hc'lt, hc'⟩ := ih (S \ M) (fun v => by
      rw [deg_sdiff M S hMS, hS v, hM v]; rfl)
    refine ⟨fun e => if e ∈ M then m else c' e, ?_, ?_⟩
    · intro e he
      dsimp only
      split_ifs with h
      · exact Nat.lt_succ_self m
      · exact Nat.lt_succ_of_lt (hc'lt e (mem_sdiff.2 ⟨he, h⟩))
    · intro v i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · have : S.filter (fun e => (if e ∈ M then m else c' e) = i) =
            (S \ M).filter (fun e => c' e = i) := by
          ext e
          simp only [mem_filter, mem_sdiff]
          constructor
          · rintro ⟨he, hc⟩
            split_ifs at hc with h
            · omega
            · exact ⟨⟨he, h⟩, hc⟩
          · rintro ⟨⟨he, h⟩, hc⟩
            exact ⟨he, by rw [if_neg h]; exact hc⟩
        rw [this]
        exact hc' v i hi
      · have : S.filter (fun e => (if e ∈ M then i else c' e) = i) = M := by
          ext e
          simp only [mem_filter]
          constructor
          · rintro ⟨he, hc⟩
            by_contra h
            rw [if_neg h] at hc
            have := hc'lt e (mem_sdiff.2 ⟨he, h⟩)
            omega
          · intro h
            exact ⟨hMS h, by rw [if_pos h]⟩
        rw [this]
        exact hM v

lemma sum_inc_eq {tail head : E → V} (S : Finset E) (m : ℕ) (c : E → ℕ)
    (hc : ∀ e ∈ S, c e < m)
    (hdeg : ∀ v, ∀ i < m, deg tail head (S.filter (fun e => c e = i)) v = 1) (w : ℕ → ℤ) (v : V) :
    ∑ e ∈ S.filter (fun e => head e = v ∨ tail e = v), w (c e) = ∑ i ∈ range m, w i := by
  rw [← sum_fiberwise_of_maps_to (g := c) (t := range m)
    (fun e he => mem_range.2 (hc e (mem_filter.1 he).1))]
  apply sum_congr rfl
  intro i hi
  rw [sum_congr rfl (fun e he => by rw [(mem_filter.1 he).2]), sum_const, nsmul_eq_mul]
  have h := hdeg v i (mem_range.1 hi)
  unfold deg at h
  rw [filter_comm, h]
  simp

lemma inc_split {tail head : E → V} {side : V → Bool}
    (hs : ∀ e, side (tail e) ≠ side (head e)) (S : Finset E) (v : V) (g : E → ℤ) :
    ∑ e ∈ S.filter (fun e => head e = v ∨ tail e = v), g e =
      ∑ e ∈ S.filter (fun e => head e = v), g e + ∑ e ∈ S.filter (fun e => tail e = v), g e := by
  rw [filter_or, sum_union]
  rw [disjoint_left]
  intro e h1 h2
  rw [mem_filter] at h1 h2
  have := hs e
  rw [h1.2, h2.2] at this
  exact this rfl

end FlowH1

namespace Stmt
def IsNowhereZeroFlow {V E : Type} [Fintype E] [DecidableEq V] (tail head : E → V)
    (k : ℕ) (f : E → ℤ) : Prop :=
  (∀ e, 0 < |f e| ∧ |f e| < k) ∧
  ∀ v : V, (∑ e ∈ Finset.univ.filter (fun e => head e = v), f e) =
    ∑ e ∈ Finset.univ.filter (fun e => tail e = v), f e

def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (tail head : E → V)
    (side : V → Bool) (d : ℕ), 2 ≤ d →
    (∀ e, side (tail e) ≠ side (head e)) →
    (∀ v, (Finset.univ.filter (fun e => head e = v)).card +
      (Finset.univ.filter (fun e => tail e = v)).card = d) →
    (∃ f : E → ℤ, IsNowhereZeroFlow tail head (if Even d then 2 else 3) f) ∧
      (Odd d → Nonempty V → ¬ ∃ g : E → ℤ, IsNowhereZeroFlow tail head 2 g)
end Stmt

open Stmt

def wEven (i : ℕ) : ℤ := if i % 2 = 0 then 1 else -1

def wOdd (i : ℕ) : ℤ := if i = 0 then 2 else if i ≤ 2 then -1 else if i % 2 = 0 then 1 else -1

lemma sum_wEven (k : ℕ) : ∑ i ∈ range (2 * k), wEven i = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih]
    simp [wEven, Nat.add_mod]

lemma sum_wOdd (k : ℕ) : ∑ i ∈ range (2 * k + 3), wOdd i = 0 := by
  induction k with
  | zero => simp [sum_range_succ, wOdd]
  | succ k ih =>
    rw [show 2 * (k + 1) + 3 = 2 * k + 3 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih]
    have h1 : (2 * k + 3) % 2 = 1 := by omega
    have h2 : (2 * k + 3 + 1) % 2 = 0 := by omega
    simp [wOdd, h1, h2]

theorem h1_holds : H1 := by
  unfold H1
  intro V E _ _ _ tail head side d hd hs hdeg
  classical
  have hdeg' : ∀ v, FlowH1.deg tail head univ v = d := by
    intro v
    unfold FlowH1.deg
    rw [filter_or, card_union_of_disjoint]
    · convert hdeg v
    · rw [disjoint_left]
      intro e h1 h2
      rw [mem_filter] at h1 h2
      have := hs e
      rw [h1.2, h2.2] at this
      exact this rfl
  obtain ⟨c, hc, hcd⟩ := FlowH1.exists_coloring hs d univ hdeg'
  refine ⟨?_, ?_⟩
  · let w : ℕ → ℤ := if Even d then wEven else wOdd
    have hw0 : ∑ i ∈ range d, w i = 0 := by
      by_cases he : Even d
      · obtain ⟨k, rfl⟩ := he
        simp only [w, if_pos (show Even (k + k) from ⟨k, rfl⟩)]
        rw [← two_mul]; exact sum_wEven k
      · obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.1 he
        simp only [w, if_neg he]
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        rw [hk, show 2 * (j + 1) + 1 = 2 * j + 3 by ring]
        exact sum_wOdd j
    have hwb : ∀ i, 0 < |w i| ∧ |w i| < (if Even d then 2 else 3 : ℕ) := by
      intro i
      by_cases he : Even d
      · simp only [w, if_pos he, wEven]
        split_ifs <;> norm_num
      · simp only [w, if_neg he, wOdd]
        split_ifs <;> norm_num
    let σ : E → ℤ := fun e => if side (tail e) = true then 1 else -1
    refine ⟨fun e => σ e * w (c e), ?_, ?_⟩
    · intro e
      have hσ : |σ e| = 1 := by
        simp only [σ]
        split_ifs <;> simp
      rw [abs_mul, hσ, one_mul]
      exact hwb (c e)
    · intro v
      have hsum := FlowH1.sum_inc_eq univ d c hc hcd w v
      rw [hw0, FlowH1.inc_split hs] at hsum
      by_cases hv : side v = true
      · have e1 : ∑ e ∈ univ.filter (fun e => head e = v), σ e * w (c e) =
            ∑ e ∈ univ.filter (fun e => head e = v), -w (c e) := by
          apply sum_congr rfl
          intro e he
          rw [mem_filter] at he
          have := hs e
          rw [he.2, hv] at this
          simp [σ, this]
        have e2 : ∑ e ∈ univ.filter (fun e => tail e = v), σ e * w (c e) =
            ∑ e ∈ univ.filter (fun e => tail e = v), w (c e) := by
          apply sum_congr rfl
          intro e he
          rw [mem_filter] at he
          simp [σ, he.2, hv]
        rw [e1, e2, sum_neg_distrib]
        linarith
      · have hv' : side v = false := by simpa using hv
        have e1 : ∑ e ∈ univ.filter (fun e => head e = v), σ e * w (c e) =
            ∑ e ∈ univ.filter (fun e => head e = v), w (c e) := by
          apply sum_congr rfl
          intro e he
          rw [mem_filter] at he
          have := hs e
          rw [he.2, hv'] at this
          simp [σ, this]
        have e2 : ∑ e ∈ univ.filter (fun e => tail e = v), σ e * w (c e) =
            ∑ e ∈ univ.filter (fun e => tail e = v), -w (c e) := by
          apply sum_congr rfl
          intro e he
          rw [mem_filter] at he
          simp [σ, he.2, hv']
        rw [e1, e2, sum_neg_distrib]
        linarith
  · rintro hodd ⟨v⟩ ⟨g, hg, hcons⟩
    have hg1 : ∀ e, ((g e : ℤ) : ZMod 2) = 1 := by
      intro e
      have h := hg e
      have : g e = 1 ∨ g e = -1 := by
        rcases abs_cases (g e) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
      rcases this with h' | h' <;> rw [h'] <;> decide
    have hc := congrArg (fun z : ℤ => (z : ZMod 2)) (hcons v)
    simp only [Int.cast_sum, hg1, sum_const, nsmul_eq_mul, mul_one] at hc
    have hd2 : ((d : ℕ) : ZMod 2) = 0 := by
      rw [← hdeg v]
      push_cast
      rw [hc]
      exact CharTwo.add_self_eq_zero _
    rw [ZMod.natCast_eq_zero_iff_even] at hd2
    exact (Nat.not_even_iff_odd.2 hodd) hd2
