import FormalConjecturesForMathlib.Analysis.Fourier.SpectralSets
import Mathlib

-- Step NowhereDenseSpectralSet.exists_nowhereDense_spectralSet.R1.H1: hypothesis H1 of reduction NowhereDenseSpectralSet.exists_nowhereDense_spectralSet.R1
-- Credit: @AscentSB

/-!
H1 is false: a bounded set of positive measure that tiles has a locally finite set of
translations, so near any point finitely many closed nowhere dense translates of its closure
cover an open ball up to a null open set, hence cover the ball, which Baire forbids.
-/

open MeasureTheory Set Metric

namespace OMA.NDTile

theorem translate_eq (Ω : Set (Fin 2 → ℝ)) (t : Fin 2 → ℝ) :
    translateSet Ω t = (fun x => x + -t) ⁻¹' Ω := by
  ext x; simp [translateSet, sub_eq_add_neg]

theorem translate_eq_image (Ω : Set (Fin 2 → ℝ)) (t : Fin 2 → ℝ) :
    translateSet Ω t = (fun x => x + t) '' Ω := by
  rw [translate_eq, Set.image_add_right]

theorem volume_translate (Ω : Set (Fin 2 → ℝ)) (t : Fin 2 → ℝ) :
    volume (translateSet Ω t) = volume Ω := by
  rw [translate_eq, measure_preimage_add_right]

theorem measurable_translate {Ω : Set (Fin 2 → ℝ)} (hm : MeasurableSet Ω) (t : Fin 2 → ℝ) :
    MeasurableSet (translateSet Ω t) := by
  rw [translate_eq]; exact (measurable_id.add_const (-t)) hm

theorem translate_subset {Ω : Set (Fin 2 → ℝ)} {R : ℝ} (hR : Ω ⊆ closedBall 0 R)
    (t : Fin 2 → ℝ) {y : Fin 2 → ℝ} (hy : y ∈ translateSet Ω t) : dist y t ≤ R := by
  have := hR hy
  simpa [dist_eq_norm] using this

theorem finite_near {Ω : Set (Fin 2 → ℝ)} {R : ℝ} (hR : Ω ⊆ closedBall 0 R)
    (hm : MeasurableSet Ω) (hpos : 0 < volume Ω) {T : Set (Fin 2 → ℝ)}
    (hdisj : ∀ {t₁ t₂ : Fin 2 → ℝ}, t₁ ∈ T → t₂ ∈ T → t₁ ≠ t₂ →
      volume (translateSet Ω t₁ ∩ translateSet Ω t₂) = 0) (M : ℝ) :
    (T ∩ closedBall 0 M).Finite := by
  by_contra hinf
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt hpos.ne'
    (measure_closedBall_lt_top (μ := volume) (x := (0 : Fin 2 → ℝ)) (r := M + R)).ne
  obtain ⟨G, hGsub, hGcard⟩ := Set.Infinite.exists_subset_card_eq hinf n
  have hU : volume (⋃ t ∈ G, translateSet Ω t) = ∑ t ∈ G, volume (translateSet Ω t) := by
    refine measure_biUnion_finset₀ ?_ ?_
    · intro a ha b hb hab
      exact hdisj (hGsub ha).1 (hGsub hb).1 hab
    · intro t _
      exact (measurable_translate hm t).nullMeasurableSet
  have hsum : ∑ t ∈ G, volume (translateSet Ω t) = n * volume Ω := by
    simp [volume_translate, hGcard]
  have hsub : (⋃ t ∈ G, translateSet Ω t) ⊆ closedBall 0 (M + R) := by
    intro y hy
    simp only [mem_iUnion] at hy
    obtain ⟨t, htG, hyt⟩ := hy
    have h1 := translate_subset hR t hyt
    have h2 : dist t 0 ≤ M := (hGsub htG).2
    rw [mem_closedBall]
    calc dist y 0 ≤ dist y t + dist t 0 := dist_triangle _ _ _
      _ ≤ R + M := add_le_add h1 h2
      _ = M + R := add_comm _ _
  have := measure_mono (μ := volume) hsub
  rw [hU, hsum] at this
  exact absurd (lt_of_lt_of_le hn this) (lt_irrefl _)

theorem not_tile (Ω : Set (Fin 2 → ℝ)) (hb : Bornology.IsBounded Ω) (hm : MeasurableSet Ω)
    (hnd : IsNowhereDense Ω) (hpos : 0 < volume Ω) : ¬ tilesByTranslation Ω := by
  rintro ⟨T, -, hcov, hdisj⟩
  obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : Fin 2 → ℝ)
  have hF := finite_near hR hm hpos hdisj (1 + R)
  set F := T ∩ closedBall 0 (1 + R)
  set C := ⋃ t ∈ F, closure (translateSet Ω t)
  have hCclosed : IsClosed C := hF.isClosed_biUnion (fun _ _ => isClosed_closure)
  have hV : IsOpen (ball (0 : Fin 2 → ℝ) 1 \ C) := isOpen_ball.sdiff hCclosed
  have hVsub : ball (0 : Fin 2 → ℝ) 1 \ C ⊆ Set.univ \ ⋃ t ∈ T, translateSet Ω t := by
    rintro y ⟨hy1, hyC⟩
    refine ⟨trivial, ?_⟩
    simp only [mem_iUnion, not_exists]
    intro t htT hyt
    apply hyC
    have h1 := translate_subset hR t hyt
    have hy1' : dist y 0 < 1 := hy1
    have htF : t ∈ F := by
      refine ⟨htT, ?_⟩
      rw [mem_closedBall]
      calc dist t 0 ≤ dist t y + dist y 0 := dist_triangle _ _ _
        _ ≤ R + 1 := by rw [dist_comm]; linarith
        _ = 1 + R := add_comm _ _
    simp only [C, mem_iUnion]
    exact ⟨t, htF, subset_closure hyt⟩
  have hVnull : volume (ball (0 : Fin 2 → ℝ) 1 \ C) = 0 :=
    measure_mono_null hVsub hcov
  have hVempty : ball (0 : Fin 2 → ℝ) 1 \ C = ∅ := (hV.measure_eq_zero_iff volume).mp hVnull
  have hballC : ball (0 : Fin 2 → ℝ) 1 ⊆ C := by
    intro y hy
    by_contra hyC
    have : y ∈ ball (0 : Fin 2 → ℝ) 1 \ C := ⟨hy, hyC⟩
    rw [hVempty] at this
    exact this
  have hCmeagre : IsMeagre C := by
    refine isMeagre_biUnion hF.countable ?_
    intro t _
    refine IsNowhereDense.isMeagre ?_
    refine IsNowhereDense.closure ?_
    rw [translate_eq_image]
    exact (Homeomorph.addRight t).isInducing.isNowhereDense_image hnd
  exact not_isMeagre_of_isOpen isOpen_ball ⟨0, mem_ball_self one_pos⟩ (hCmeagre.mono hballC)

end OMA.NDTile

theorem disproof_H1 : ¬ (∃ Ω : Set (Fin 2 → ℝ),
    Bornology.IsBounded Ω ∧ MeasurableSet Ω ∧ IsNowhereDense Ω ∧ 0 < volume Ω ∧
      tilesByTranslation Ω) := by
  rintro ⟨Ω, hb, hm, hnd, hpos, htile⟩
  exact OMA.NDTile.not_tile Ω hb hm hnd hpos htile

#print axioms disproof_H1
