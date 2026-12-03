import OMAReductions.R_Bloch_blochConstant_exact_value_R1_H2_R1

-- Step Bloch.blochConstant_exact_value.R1.H2.R1.H1: hypothesis H1 of reduction Bloch.blochConstant_exact_value.R1.H2.R1
-- Credit: @AscentSB

open Metric Set in
theorem OMA.solution : OMA.R_Bloch_blochConstant_exact_value_R1_H2_R1.H1 := by
  intro h
  set V := Real.Gamma (1 / 3) * Real.Gamma (11 / 12) /
    (Real.Gamma (1 / 4) * Real.sqrt (1 + Real.sqrt 3)) with hV
  have hVpos : 0 < V := by
    have h1 := Real.Gamma_pos_of_pos (show (0:ℝ) < 1/3 by norm_num)
    have h2 := Real.Gamma_pos_of_pos (show (0:ℝ) < 11/12 by norm_num)
    have h3 := Real.Gamma_pos_of_pos (show (0:ℝ) < 1/4 by norm_num)
    have h4 : 0 < Real.sqrt (1 + Real.sqrt 3) := Real.sqrt_pos.2 (by positivity)
    positivity
  have hbdd : BddAbove {B : ℝ | ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) → deriv f 0 = 1 →
      ∃ S, IsOpen S ∧ S ⊆ ball 0 1 ∧ ∃ x, f '' S = ball x B ∧ InjOn f S} := by
    refine ⟨1, fun B hB => ?_⟩
    obtain ⟨S, -, hS, x, hx, -⟩ := hB id differentiableOn_id (by simp)
    by_contra hlt
    push_neg at hlt
    have hsub : ball x B ⊆ ball (0:ℂ) 1 := by rw [← hx, image_id]; exact hS
    have := Bloch.radius_le_of_ball_subset_ball (𝕜 := ℂ) (by linarith) hsub
    linarith
  have hmem : ∀ B, 0 < B → B < V → B ∈ {B : ℝ | ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) →
      deriv f 0 = 1 → ∃ S, IsOpen S ∧ S ⊆ ball 0 1 ∧ ∃ x, f '' S = ball x B ∧ InjOn f S} := by
    intro B hB hBV f hf hd
    obtain ⟨S, hSo, hS, x, hx, hinj⟩ := h B hB hBV (fun z => f z - f 0) (hf.sub_const _)
      (by simp) (by rw [deriv_sub_const]; exact hd)
    refine ⟨S, hSo, hS, x + f 0, ?_, ?_⟩
    · have : f '' S = (fun w => w + f 0) '' ((fun z => f z - f 0) '' S) := by
        rw [image_image]; simp
      rw [this, hx, image_add_right]
      ext w
      simp only [mem_preimage, mem_ball, dist_eq_norm]
      ring_nf
    · intro a ha b hb hab
      exact hinj ha hb (by simp [hab])
  unfold Bloch.blochConstant
  refine le_of_forall_lt fun c hc => ?_
  set B := (max c (V / 2) + V) / 2
  have hmax : max c (V / 2) < V := max_lt hc (by linarith)
  have hcB : c < B := by
    have := le_max_left c (V / 2); simp only [B]; linarith
  have hB0 : 0 < B := by
    have := le_max_right c (V / 2); simp only [B]; linarith
  have hBV : B < V := by simp only [B]; linarith
  exact lt_of_lt_of_le hcB (le_csSup hbdd (hmem B hB0 hBV))
