import OMAReductions.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R1

-- Step HardyLittlewood.first_hardy_littlewood_conjecture.R2.H2.R1.H1: hypothesis H1 of reduction HardyLittlewood.first_hardy_littlewood_conjecture.R2.H2.R1
-- Credit: @AscentSB
-- H1 := ∀ (F : ℝ → ℝ) (c : ℝ), Monotone F → 0 ≤ c →     Tendsto (fun x : ℝ => (∫ t in 0..x, F t) / x ^ 2) atTop (𝓝 (c / 2)) →     Tendsto (fun x : ℝ => F x / x) atTop (𝓝 c)
-- Monotone Tauberian lemma: compare F(x) with the averages of F over [x, (1+h)x] and [(1-h)x, x].

open Filter Topology

theorem OMA.solution : OMA.R_HardyLittlewood_first_hardy_littlewood_conjecture_R2_H2_R1.H1 := by
  intro F c hF hc hg
  set g : ℝ → ℝ := fun x => (∫ t in 0..x, F t) / x ^ 2 with hgdef
  have hint : ∀ a b : ℝ, IntervalIntegrable F MeasureTheory.volume a b :=
    fun a b => hF.intervalIntegrable
  -- shifted limits
  have hscale : ∀ r : ℝ, 0 < r → Tendsto (fun x => g (r * x)) atTop (𝓝 (c / 2)) :=
    fun r hr => hg.comp (tendsto_id.const_mul_atTop hr)
  -- upper comparison
  have upper : ∀ h : ℝ, 0 < h → ∀ x : ℝ, 0 < x →
      F x / x ≤ ((1 + h) ^ 2 * g ((1 + h) * x) - g x) / h := by
    intro h hh x hx
    have hsub : (∫ t in (0:ℝ)..((1 + h) * x), F t) - (∫ t in (0:ℝ)..x, F t)
        = ∫ t in x..((1 + h) * x), F t :=
      intervalIntegral.integral_interval_sub_left (hint _ _) (hint _ _)
    have hle : x ≤ (1 + h) * x := by nlinarith
    have hmono : ∫ t in x..((1 + h) * x), F x ≤ ∫ t in x..((1 + h) * x), F t :=
      intervalIntegral.integral_mono_on hle intervalIntegrable_const (hint _ _)
        (fun t ht => hF ht.1)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have key : ((1 + h) ^ 2 * g ((1 + h) * x) - g x) / h
        = ((∫ t in (0:ℝ)..((1 + h) * x), F t) - (∫ t in (0:ℝ)..x, F t)) / (h * x ^ 2) := by
      simp only [hgdef]
      field_simp
    rw [key, hsub, div_le_div_iff₀ hx (by positivity)]
    nlinarith
  -- lower comparison
  have lower : ∀ h : ℝ, 0 < h → h < 1 → ∀ x : ℝ, 0 < x →
      (g x - (1 - h) ^ 2 * g ((1 - h) * x)) / h ≤ F x / x := by
    intro h hh h1 x hx
    have hsub : (∫ t in (0:ℝ)..x, F t) - (∫ t in (0:ℝ)..((1 - h) * x), F t)
        = ∫ t in ((1 - h) * x)..x, F t :=
      intervalIntegral.integral_interval_sub_left (hint _ _) (hint _ _)
    have hle : (1 - h) * x ≤ x := by nlinarith
    have hmono : ∫ t in ((1 - h) * x)..x, F t ≤ ∫ t in ((1 - h) * x)..x, F x :=
      intervalIntegral.integral_mono_on hle (hint _ _) intervalIntegrable_const
        (fun t ht => hF ht.2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    have h1h : 0 < 1 - h := by linarith
    have key : (g x - (1 - h) ^ 2 * g ((1 - h) * x)) / h
        = ((∫ t in (0:ℝ)..x, F t) - (∫ t in (0:ℝ)..((1 - h) * x), F t)) / (h * x ^ 2) := by
      simp only [hgdef]
      field_simp
    rw [key, hsub, div_le_div_iff₀ (by positivity) hx]
    nlinarith
  rw [tendsto_order]
  constructor
  · intro a ha
    set h : ℝ := min (1 / 2) ((c - a) / (c + 1)) with hh
    have hpos : 0 < h := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
    have h1 : h < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hca : c * h < c - a := by
      have : h ≤ (c - a) / (c + 1) := min_le_right _ _
      have h2 : (c + 1) * h ≤ c - a := by
        rw [le_div_iff₀ (by linarith)] at this; linarith
      nlinarith
    have hL : Tendsto (fun x => (g x - (1 - h) ^ 2 * g ((1 - h) * x)) / h) atTop
        (𝓝 ((c / 2 - (1 - h) ^ 2 * (c / 2)) / h)) :=
      (hg.sub ((hscale (1 - h) (by linarith)).const_mul _)).div_const _
    have hlim : a < (c / 2 - (1 - h) ^ 2 * (c / 2)) / h := by
      rw [lt_div_iff₀ hpos]; nlinarith
    filter_upwards [hL.eventually (lt_mem_nhds hlim), eventually_gt_atTop 0] with x hx hx0
    exact lt_of_lt_of_le hx (lower h hpos h1 x hx0)
  · intro b hb
    set h : ℝ := min (1 / 2) ((b - c) / (c + 1)) with hh
    have hpos : 0 < h := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
    have hcb : c * h < b - c := by
      have : h ≤ (b - c) / (c + 1) := min_le_right _ _
      have h2 : (c + 1) * h ≤ b - c := by
        rw [le_div_iff₀ (by linarith)] at this; linarith
      nlinarith
    have hU : Tendsto (fun x => ((1 + h) ^ 2 * g ((1 + h) * x) - g x) / h) atTop
        (𝓝 (((1 + h) ^ 2 * (c / 2) - c / 2) / h)) :=
      (((hscale (1 + h) (by linarith)).const_mul _).sub hg).div_const _
    have hlim : ((1 + h) ^ 2 * (c / 2) - c / 2) / h < b := by
      rw [div_lt_iff₀ hpos]; nlinarith
    filter_upwards [hU.eventually (gt_mem_nhds hlim), eventually_gt_atTop 0] with x hx hx0
    exact lt_of_le_of_lt (upper h hpos x hx0) hx
