import FormalConjectures.ErdosProblems.«508»

open SimpleGraph
open scoped EuclideanGeometry

namespace HN

/-- Some lattice point is within squared distance 1/3 in triangular coordinates. -/
lemma cover (α β : ℝ) : ∃ a b : ℤ,
    (α - a) ^ 2 + (α - a) * (β - b) + (β - b) ^ 2 ≤ 1 / 3 := by
  have h1 := Int.floor_le α
  have h2 := Int.lt_floor_add_one α
  have h3 := Int.floor_le β
  have h4 := Int.lt_floor_add_one β
  obtain ⟨x, hx⟩ : ∃ x, x = α - ⌊α⌋ := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = β - ⌊β⌋ := ⟨_, rfl⟩
  have x0 : 0 ≤ x := by linarith
  have x1 : x ≤ 1 := by linarith
  have y0 : 0 ≤ y := by linarith
  have y1 : y ≤ 1 := by linarith
  by_contra! h
  have p00 := h ⌊α⌋ ⌊β⌋
  have p10 := h (⌊α⌋ + 1) ⌊β⌋
  have p01 := h ⌊α⌋ (⌊β⌋ + 1)
  have p11 := h (⌊α⌋ + 1) (⌊β⌋ + 1)
  push_cast at p10 p01 p11
  have e1 : α - (⌊α⌋ + 1) = x - 1 := by linarith
  have e2 : β - (⌊β⌋ + 1) = y - 1 := by linarith
  rw [← hx, ← hy] at p00
  rw [e1, ← hy] at p10
  rw [← hx, e2] at p01
  rw [e1, e2] at p11
  rcases le_total (x + y) 1 with hs | hs
  · nlinarith [mul_le_mul_of_nonneg_left p00.le (sub_nonneg.2 hs), mul_le_mul_of_nonneg_left p10.le x0,
      mul_le_mul_of_nonneg_left p01.le y0, sq_nonneg (x - y), sq_nonneg (x + y - 2 / 3),
      sq_nonneg (x - 1 / 3), sq_nonneg (y - 1 / 3)]
  · nlinarith [mul_le_mul_of_nonneg_left p11.le (sub_nonneg.2 hs),
      mul_le_mul_of_nonneg_left p10.le (sub_nonneg.2 y1),
      mul_le_mul_of_nonneg_left p01.le (sub_nonneg.2 x1), sq_nonneg (x - y), sq_nonneg (x + y - 4 / 3),
      sq_nonneg (x - 2 / 3), sq_nonneg (y - 2 / 3)]

/-- Distinct lattice points of the same colour have norm form at least 7. -/
lemma sep (a b : ℤ) (h : ((a + 3 * b : ℤ) : ZMod 7) = 0) (hne : ¬ (a = 0 ∧ b = 0)) :
    7 ≤ a ^ 2 + a * b + b ^ 2 := by
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 7).1 h
  have ha : a = 7 * k - 3 * b := by push_cast at hk; linarith
  subst ha
  have hpos : 0 < (7 * k - 3 * b) ^ 2 + (7 * k - 3 * b) * b + b ^ 2 := by
    by_contra! hle
    have hb : b = 0 := by nlinarith [sq_nonneg (2 * (7 * k - 3 * b) + b), sq_nonneg b]
    subst hb
    have : k = 0 := by nlinarith [sq_nonneg k]
    subst this
    exact hne ⟨by ring, rfl⟩
  have e : (7 * k - 3 * b) ^ 2 + (7 * k - 3 * b) * b + b ^ 2 = 7 * (7 * k ^ 2 - 5 * k * b + b ^ 2) := by ring
  rw [e] at hpos ⊢
  omega

/-- The triangular norm of the plane point `(x, y)`, scaled so that lattice spacing is 4/5. -/
lemma dist_sq (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

noncomputable def B (p : EuclideanSpace ℝ (Fin 2)) : ℝ := 5 / 4 * (2 / √3 * p 1)
noncomputable def A (p : EuclideanSpace ℝ (Fin 2)) : ℝ := 5 / 4 * p 0 - B p / 2

lemma form (p q : EuclideanSpace ℝ (Fin 2)) :
    (A p - A q) ^ 2 + (A p - A q) * (B p - B q) + (B p - B q) ^ 2 = 25 / 16 * dist p q ^ 2 := by
  have h3 : (√3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h0 : (√3 : ℝ) ≠ 0 := by positivity
  have hb : (B p - B q) ^ 2 * 3 = 25 / 4 * (p 1 - q 1) ^ 2 := by
    unfold B; field_simp; rw [h3]; ring
  rw [dist_sq]
  have : A p - A q = 5 / 4 * (p 0 - q 0) - (B p - B q) / 2 := by unfold A; ring
  rw [this]; nlinarith

/-- Triangle inequality for the norm form, in squared form. -/
lemma tri (x y u v r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) (h1 : x ^ 2 + x * y + y ^ 2 ≤ r ^ 2)
    (h2 : u ^ 2 + u * v + v ^ 2 ≤ s ^ 2) :
    (x + u) ^ 2 + (x + u) * (y + v) + (y + v) ^ 2 ≤ (r + s) ^ 2 := by
  have hc : (2 * x * u + x * v + y * u + 2 * y * v) ≤ 2 * (r * s) := by
    apply le_of_sq_le_sq _ (by positivity)
    have : (2 * x * u + x * v + y * u + 2 * y * v) ^ 2
        = 4 * ((x ^ 2 + x * y + y ^ 2) * (u ^ 2 + u * v + v ^ 2)) - 3 * (x * v - y * u) ^ 2 := by ring
    rw [this]
    have hm := mul_le_mul h1 h2 (by nlinarith [sq_nonneg (u + v), sq_nonneg u, sq_nonneg v]) (by positivity)
    nlinarith [sq_nonneg (x * v - y * u)]
  nlinarith

theorem atMostSeven :
    SimpleGraph.chromaticNumber (UnitDistancePlaneGraph Set.univ) ≤ 7 := by
  choose a b hab using fun p : EuclideanSpace ℝ (Fin 2) => cover (A p) (B p)
  have hcol : (UnitDistancePlaneGraph Set.univ).Coloring (ZMod 7) :=
    SimpleGraph.Coloring.mk (fun p => ((a p.1 + 3 * b p.1 : ℤ) : ZMod 7)) (by
      intro p q hadj heq
      have hd : dist p.1 q.1 = 1 := by simpa [UnitDistancePlaneGraph, Subtype.dist_eq] using hadj
      have hf := form p.1 q.1
      rw [hd] at hf
      have hp := hab p.1
      have hq := hab q.1
      by_cases hz : a p.1 - a q.1 = 0 ∧ b p.1 - b q.1 = 0
      · have e1 : (a p.1 : ℝ) = a q.1 := by exact_mod_cast sub_eq_zero.1 hz.1
        have e2 : (b p.1 : ℝ) = b q.1 := by exact_mod_cast sub_eq_zero.1 hz.2
        rw [e1, e2] at hp
        have := tri (A p.1 - a q.1) (B p.1 - b q.1) (a q.1 - A q.1) (b q.1 - B q.1) (3 / 5) (3 / 5)
          (by norm_num) (by norm_num) (by linarith) (by nlinarith)
        nlinarith
      · have h7 := sep (a p.1 - a q.1) (b p.1 - b q.1) (by
          have := sub_eq_zero.2 heq
          push_cast at this ⊢
          linear_combination this) hz
        have h7' : (7 : ℝ) ≤ ((a p.1 : ℝ) - a q.1) ^ 2 + (a p.1 - a q.1) * (b p.1 - b q.1)
            + ((b p.1 : ℝ) - b q.1) ^ 2 := by exact_mod_cast h7
        have t1 := tri (a p.1 - A p.1) (b p.1 - B p.1) (A p.1 - A q.1) (B p.1 - B q.1) (29 / 50) (5 / 4)
          (by norm_num) (by norm_num) (by nlinarith) (by linarith)
        have t2 := tri (a p.1 - A p.1 + (A p.1 - A q.1)) (b p.1 - B p.1 + (B p.1 - B q.1))
          (A q.1 - a q.1) (B q.1 - b q.1) (29 / 50 + 5 / 4) (29 / 50) (by norm_num) (by norm_num) t1 (by linarith)
        nlinarith)
  have := hcol.colorable.chromaticNumber_le
  simpa [ZMod.card] using this

/-- The answer is 7 exactly when the plane has no proper 6-colouring. -/
theorem eq_seven_iff :
    SimpleGraph.chromaticNumber (UnitDistancePlaneGraph Set.univ) = 7 ↔
      ¬ (UnitDistancePlaneGraph Set.univ).Colorable 6 := by
  rw [← SimpleGraph.chromaticNumber_le_iff_colorable]
  constructor
  · intro h h6
    rw [h] at h6
    exact absurd h6 (by decide)
  · intro h
    refine le_antisymm atMostSeven ?_
    have := Order.add_one_le_of_lt (not_le.1 h)
    norm_num at this
    exact this

end HN
#print axioms HN.eq_seven_iff
#print axioms HN.atMostSeven
