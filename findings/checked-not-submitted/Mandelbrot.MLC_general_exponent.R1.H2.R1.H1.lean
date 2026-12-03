import FormalConjectures.Wikipedia.Mandelbrot

open Topology Set Filter Bornology Metric ComplexConjugate

namespace MandH1

lemma iter_conj (n : ℕ) (c : ℂ) (k : ℕ) :
    (fun z => z ^ n + conj c)^[k] 0 = conj ((fun z => z ^ n + c)^[k] 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    simp [map_pow]

lemma conj_mem {n : ℕ} {c : ℂ} (h : c ∈ Mandelbrot.multibrotSet n) :
    conj c ∈ Mandelbrot.multibrotSet n := by
  intro ht
  apply h
  rw [← tendsto_norm_atTop_iff_cobounded] at ht ⊢
  simpa [iter_conj] using ht

lemma conj_mem_iff {n : ℕ} {c : ℂ} :
    conj c ∈ Mandelbrot.multibrotSet n ↔ c ∈ Mandelbrot.multibrotSet n :=
  ⟨fun h => by simpa using conj_mem h, conj_mem⟩

lemma all_points
    (h : ∀ n : ℕ, 2 ≤ n → ∀ c : ℂ, c ∈ Mandelbrot.multibrotSet n → 0 ≤ c.im →
      ∀ m : ℕ, ∃ (U : Set ℂ) (δ : ℝ), 0 < δ ∧
        IsPreconnected U ∧
        Mandelbrot.multibrotSet n ∩ Metric.ball c δ ⊆ U ∧
        U ⊆ Mandelbrot.multibrotSet n ∩ Metric.ball c (1 / ((m : ℝ) + 1)))
    (n : ℕ) (hn : 2 ≤ n) (c : ℂ) (hc : c ∈ Mandelbrot.multibrotSet n) (m : ℕ) :
    ∃ (U : Set ℂ) (δ : ℝ), 0 < δ ∧
        IsPreconnected U ∧
        Mandelbrot.multibrotSet n ∩ Metric.ball c δ ⊆ U ∧
        U ⊆ Mandelbrot.multibrotSet n ∩ Metric.ball c (1 / ((m : ℝ) + 1)) := by
  rcases le_or_gt 0 c.im with him | him
  · exact h n hn c hc him m
  · obtain ⟨U, δ, hδ, hU, h1, h2⟩ :=
      h n hn (conj c) (conj_mem hc) (by simp; linarith) m
    refine ⟨conj '' U, δ, hδ, hU.image _ Complex.continuous_conj.continuousOn, ?_, ?_⟩
    · intro z hz
      refine ⟨conj z, h1 ⟨conj_mem hz.1, ?_⟩, by simp⟩
      have := hz.2
      rw [mem_ball] at this ⊢
      rwa [Complex.dist_conj_conj]
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨hzM, hzb⟩ := h2 hz
      refine ⟨conj_mem hzM, ?_⟩
      rw [mem_ball] at hzb ⊢
      have := Complex.dist_conj_conj z (conj c)
      simp only [Complex.conj_conj] at this
      rwa [this]

end MandH1

theorem mand_h1 :
    (∀ n : ℕ, 2 ≤ n → ∀ c : ℂ, c ∈ Mandelbrot.multibrotSet n → 0 ≤ c.im →
      ∀ m : ℕ, ∃ (U : Set ℂ) (δ : ℝ), 0 < δ ∧
        IsPreconnected U ∧
        Mandelbrot.multibrotSet n ∩ Metric.ball c δ ⊆ U ∧
        U ⊆ Mandelbrot.multibrotSet n ∩ Metric.ball c (1 / ((m : ℝ) + 1))) →
    (∀ n : ℕ, 2 ≤ n → LocallyConnectedSpace (Mandelbrot.multibrotSet n)) := by
  intro h n hn
  rw [locallyConnectedSpace_iff_connected_subsets]
  rintro ⟨x, hx⟩ W hW
  rw [nhds_subtype, mem_comap] at hW
  obtain ⟨T, hT, hTW⟩ := hW
  obtain ⟨ε, hε, hεT⟩ := Metric.mem_nhds_iff.1 hT
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨U, δ, hδ, hU, h1, h2⟩ := MandH1.all_points h n hn x hx m
  refine ⟨Subtype.val ⁻¹' U, ?_, ?_, ?_⟩
  · rw [nhds_subtype, mem_comap]
    refine ⟨ball x δ, ball_mem_nhds x hδ, ?_⟩
    intro z hz
    exact h1 ⟨z.2, hz⟩
  · have hU' : Subtype.val '' (Subtype.val ⁻¹' U : Set (Mandelbrot.multibrotSet n)) = U := by
      rw [Subtype.image_preimage_coe]
      exact inter_eq_right.2 (fun z hz => (h2 hz).1)
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, hU']
    exact hU
  · intro z hz
    apply hTW
    apply hεT
    have := (h2 hz).2
    rw [mem_ball] at this ⊢
    linarith
