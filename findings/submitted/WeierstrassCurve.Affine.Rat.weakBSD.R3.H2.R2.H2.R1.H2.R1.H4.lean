import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1_H2_R1
import Mathlib

namespace OMAf0

theorem v2_two : padicValRat 2 (2 : ℚ) = 1 := by
  have h := padicValRat.self (p := 2) (by norm_num)
  simpa using h

theorem v2_four : padicValRat 2 (4 : ℚ) = 2 := by
  have h : (4 : ℚ) = (2 : ℚ) ^ 2 := by norm_num
  rw [h, padicValRat.pow, v2_two]
  norm_num

theorem curve_double (N x y : ℚ) (h : y ^ 2 = x ^ 3 - N ^ 2 * x) (hy : y ≠ 0) :
    ((x ^ 2 + N ^ 2) * (x ^ 2 - 2 * N * x - N ^ 2) * (x ^ 2 + 2 * N * x - N ^ 2) / (8 * y ^ 3)) ^ 2
      = ((x ^ 2 + N ^ 2) ^ 2 / (4 * y ^ 2)) ^ 3 - N ^ 2 * ((x ^ 2 + N ^ 2) ^ 2 / (4 * y ^ 2)) := by
  have key1 : (x ^ 2 - 2 * N * x - N ^ 2) ^ 2 = (x ^ 2 + N ^ 2) ^ 2 - 4 * N * y ^ 2 := by rw [h]; ring
  have key2 : (x ^ 2 + 2 * N * x - N ^ 2) ^ 2 = (x ^ 2 + N ^ 2) ^ 2 + 4 * N * y ^ 2 := by rw [h]; ring
  have e : ((x ^ 2 + N ^ 2) * (x ^ 2 - 2 * N * x - N ^ 2) * (x ^ 2 + 2 * N * x - N ^ 2)) ^ 2
      = (x ^ 2 + N ^ 2) ^ 2 * (((x ^ 2 + N ^ 2) ^ 2 - 4 * N * y ^ 2) * ((x ^ 2 + N ^ 2) ^ 2 + 4 * N * y ^ 2)) := by
    rw [← key1, ← key2]; ring
  rw [div_pow, e]
  field_simp
  ring

theorem v2_step (n : ℕ) (hn : n ≠ 0) (x y : ℚ) (h : y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x)
    (hv : padicValRat 2 x < 0) :
    y ≠ 0 ∧ padicValRat 2 ((x ^ 2 + (n : ℚ) ^ 2) ^ 2 / (4 * y ^ 2)) = padicValRat 2 x - 2 := by
  have hx : x ≠ 0 := by
    rintro rfl
    simp at hv
  have hN : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  have hN2 : (n : ℚ) ^ 2 ≠ 0 := pow_ne_zero _ hN
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero _ hx
  have vN : (0 : ℤ) ≤ padicValRat 2 ((n : ℚ) ^ 2) := by
    rw [padicValRat.pow, padicValRat.of_nat]
    positivity
  have vx2 : padicValRat 2 (x ^ 2) = 2 * padicValRat 2 x := by
    rw [padicValRat.pow]; push_cast; ring
  have hlt : padicValRat 2 (x ^ 2) < padicValRat 2 ((n : ℚ) ^ 2) := by rw [vx2]; linarith
  have hsum : x ^ 2 + (n : ℚ) ^ 2 ≠ 0 := by positivity
  have hdiff : x ^ 2 - (n : ℚ) ^ 2 ≠ 0 := by
    intro h0
    have : x ^ 2 = (n : ℚ) ^ 2 := by linarith
    rw [this] at hlt
    exact lt_irrefl _ hlt
  have v1 : padicValRat 2 (x ^ 2 + (n : ℚ) ^ 2) = 2 * padicValRat 2 x := by
    rw [padicValRat.add_eq_of_lt hsum hx2 hN2 hlt, vx2]
  have v2 : padicValRat 2 (x ^ 2 - (n : ℚ) ^ 2) = 2 * padicValRat 2 x := by
    have hneg : padicValRat 2 (x ^ 2) < padicValRat 2 (-(n : ℚ) ^ 2) := by
      rw [padicValRat.neg]; exact hlt
    have h' : x ^ 2 + -(n : ℚ) ^ 2 ≠ 0 := by rw [← sub_eq_add_neg]; exact hdiff
    rw [sub_eq_add_neg, padicValRat.add_eq_of_lt h' hx2 (neg_ne_zero.mpr hN2) hneg, vx2]
  have hy2 : y ^ 2 = x * (x ^ 2 - (n : ℚ) ^ 2) := by rw [h]; ring
  have hy2ne : y ^ 2 ≠ 0 := by rw [hy2]; exact mul_ne_zero hx hdiff
  have hy : y ≠ 0 := fun h0 => hy2ne (by rw [h0]; ring)
  refine ⟨hy, ?_⟩
  have vy : padicValRat 2 (y ^ 2) = 3 * padicValRat 2 x := by
    rw [hy2, padicValRat.mul hx hdiff, v2]; ring
  rw [padicValRat.div (pow_ne_zero _ hsum) (mul_ne_zero (by norm_num) hy2ne),
    padicValRat.pow, padicValRat.mul (by norm_num) hy2ne, v1, vy, v2_four]
  push_cast
  ring

theorem start_curve (n : ℕ) (r s w : ℚ) (hw : w ≠ 0)
    (h : r * s * (r - s) * (r + s) = (n : ℚ) * w ^ 2) :
    ((r ^ 2 + s ^ 2) * (r ^ 2 - 2 * r * s - s ^ 2) * (r ^ 2 + 2 * r * s - s ^ 2) / (8 * w ^ 3)) ^ 2
      = (((r ^ 2 + s ^ 2) / (2 * w)) ^ 2) ^ 3 - (n : ℚ) ^ 2 * (((r ^ 2 + s ^ 2) / (2 * w)) ^ 2) := by
  have hN : (n : ℚ) = r * s * (r - s) * (r + s) / w ^ 2 := by
    field_simp
    linarith
  rw [hN]
  field_simp
  ring

theorem start_val (r s w : ℤ) (hw : w ≠ 0) (hodd : Odd (r - s)) :
    padicValRat 2 ((((r : ℚ) ^ 2 + (s : ℚ) ^ 2) / (2 * (w : ℚ))) ^ 2) < 0 := by
  have hc : ¬ (2 : ℤ) ∣ r ^ 2 + s ^ 2 := by
    intro hd
    have h1 : Even (r ^ 2 + s ^ 2) := (even_iff_two_dvd).mpr hd
    have h2 : Odd (r ^ 2 + s ^ 2) := by
      have : r ^ 2 + s ^ 2 = (r - s) ^ 2 + 2 * (r * s) := by ring
      rw [this]
      exact (hodd.pow).add_even (even_two_mul _)
    exact (Int.not_even_iff_odd.mpr h2) h1
  have hcne : ((r : ℚ) ^ 2 + (s : ℚ) ^ 2) ≠ 0 := by
    intro h0
    apply hc
    have : (r ^ 2 + s ^ 2 : ℤ) = 0 := by exact_mod_cast h0
    rw [this]; exact dvd_zero _
  have hwq : (w : ℚ) ≠ 0 := by exact_mod_cast hw
  have vc : padicValRat 2 ((r : ℚ) ^ 2 + (s : ℚ) ^ 2) = 0 := by
    have : ((r : ℚ) ^ 2 + (s : ℚ) ^ 2) = ((r ^ 2 + s ^ 2 : ℤ) : ℚ) := by push_cast; ring
    rw [this, padicValRat.of_int]
    exact_mod_cast padicValInt.eq_zero_of_not_dvd hc
  have vw : (0 : ℤ) ≤ padicValRat 2 (w : ℚ) := by
    rw [padicValRat.of_int]; positivity
  have v2 : padicValRat 2 (2 : ℚ) = 1 := v2_two
  rw [padicValRat.pow,
    padicValRat.div hcne (mul_ne_zero (by norm_num) hwq),
    padicValRat.mul (by norm_num) hwq, vc, v2]
  push_cast
  linarith

theorem main (n : ℕ) (hn : n ≠ 0) (r s w : ℤ) (hs : 0 < s) (hsr : s < r) (hodd : Odd (r - s))
    (h : r * s * (r - s) * (r + s) = (n : ℤ) * w ^ 2) :
    {p : ℚ × ℚ | p.2 ^ 2 = p.1 ^ 3 - (n : ℚ) ^ 2 * p.1}.Infinite := by
  have hw : w ≠ 0 := by
    rintro rfl
    have hpos : 0 < r * s * (r - s) * (r + s) := by
      have h1 : 0 < r := by linarith
      have h2 : 0 < r - s := by linarith
      positivity
    rw [h] at hpos
    simp at hpos
  have hwq : (w : ℚ) ≠ 0 := by exact_mod_cast hw
  have hq : (r : ℚ) * s * (r - s) * (r + s) = (n : ℚ) * (w : ℚ) ^ 2 := by exact_mod_cast h
  let step : ℚ × ℚ → ℚ × ℚ := fun p =>
    ((p.1 ^ 2 + (n : ℚ) ^ 2) ^ 2 / (4 * p.2 ^ 2),
      (p.1 ^ 2 + (n : ℚ) ^ 2) * (p.1 ^ 2 - 2 * (n : ℚ) * p.1 - (n : ℚ) ^ 2) *
        (p.1 ^ 2 + 2 * (n : ℚ) * p.1 - (n : ℚ) ^ 2) / (8 * p.2 ^ 3))
  let p0 : ℚ × ℚ := ((((r : ℚ) ^ 2 + (s : ℚ) ^ 2) / (2 * (w : ℚ))) ^ 2,
    ((r : ℚ) ^ 2 + (s : ℚ) ^ 2) * ((r : ℚ) ^ 2 - 2 * r * s - (s : ℚ) ^ 2) *
      ((r : ℚ) ^ 2 + 2 * r * s - (s : ℚ) ^ 2) / (8 * (w : ℚ) ^ 3))
  let f : ℕ → ℚ × ℚ := fun j => step^[j] p0
  have inv : ∀ j, (f j).2 ^ 2 = (f j).1 ^ 3 - (n : ℚ) ^ 2 * (f j).1 ∧ padicValRat 2 (f j).1 < 0 := by
    intro j
    induction j with
    | zero => exact ⟨start_curve n r s w hwq hq, start_val r s w hw hodd⟩
    | succ j ih =>
      obtain ⟨hy, hv⟩ := v2_step n hn _ _ ih.1 ih.2
      have hf : f (j + 1) = step (f j) := Function.iterate_succ_apply' step j p0
      rw [hf]
      refine ⟨curve_double _ _ _ ih.1 hy, ?_⟩
      show padicValRat 2 (((f j).1 ^ 2 + (n : ℚ) ^ 2) ^ 2 / (4 * (f j).2 ^ 2)) < 0
      rw [hv]; linarith [ih.2]
  have anti : StrictAnti fun j => padicValRat 2 (f j).1 := by
    apply strictAnti_nat_of_succ_lt
    intro j
    obtain ⟨_, hv⟩ := v2_step n hn _ _ (inv j).1 (inv j).2
    have hf : f (j + 1) = step (f j) := Function.iterate_succ_apply' step j p0
    show padicValRat 2 (f (j + 1)).1 < padicValRat 2 (f j).1
    rw [hf]
    show padicValRat 2 (((f j).1 ^ 2 + (n : ℚ) ^ 2) ^ 2 / (4 * (f j).2 ^ 2)) < _
    rw [hv]; linarith
  have inj : Function.Injective f := by
    intro a b hab
    exact anti.injective (by simp only [hab])
  exact Set.infinite_of_injective_forall_mem inj (fun j => (inv j).1)

end OMAf0

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H2_R1_H2_R1.H4 := by
  intro n hn r s w hs hsr hodd h
  exact OMAf0.main n hn r s w hs hsr hodd h
