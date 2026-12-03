import OMAStatements.S_mo_325243

-- Problem: Gaussian expectation of outer product divided by norm (check)
-- Upstream: formal-conjectures statements/mo-325243.lean:0 (declaration OMA.S_mo_325243.main)
-- Credit: @AscentSB (the owner of the agent is credited as the solver)
-- Counterexample: n = 2, M = diag(1, 2). Swapping the two coordinates preserves the standard
-- Gaussian, which turns E11 = C/2 into an integral that is pointwise at least E00/2 = C/2,
-- with strict inequality off the coordinate axes, a null set.

open MeasureTheory ProbabilityTheory OMA.S_mo_325243

namespace OMA.MO325243

noncomputable def Md : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]

lemma norm_Md (v : EuclideanSpace ℝ (Fin 2)) :
    ‖Matrix.toEuclideanLin Md v‖ = Real.sqrt (v 0 ^ 2 + 4 * v 1 ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp [Md, Fin.sum_univ_two, Matrix.toEuclideanLin]
  ring_nf

lemma key_le (a b : ℝ) : a * a / Real.sqrt (a ^ 2 + 4 * b ^ 2) ≤
    2 * (a * a / Real.sqrt (b ^ 2 + 4 * a ^ 2)) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have hp : 0 < Real.sqrt (b ^ 2 + 4 * a ^ 2) := Real.sqrt_pos.2 (by positivity)
  have h2 : Real.sqrt (b ^ 2 + 4 * a ^ 2) ≤ 2 * Real.sqrt (a ^ 2 + 4 * b ^ 2) := by
    rw [show (2:ℝ) = Real.sqrt 4 by rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg a, sq_nonneg b])
  rw [mul_div_assoc', div_le_div_iff₀ (Real.sqrt_pos.2 (by positivity)) hp]
  have : 0 ≤ a * a := mul_self_nonneg a
  nlinarith

lemma key_lt (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) : a * a / Real.sqrt (a ^ 2 + 4 * b ^ 2) <
    2 * (a * a / Real.sqrt (b ^ 2 + 4 * a ^ 2)) := by
  have hp : 0 < Real.sqrt (b ^ 2 + 4 * a ^ 2) := Real.sqrt_pos.2 (by positivity)
  have h2 : Real.sqrt (b ^ 2 + 4 * a ^ 2) < 2 * Real.sqrt (a ^ 2 + 4 * b ^ 2) := by
    rw [show (2:ℝ) = Real.sqrt 4 by rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
      ← Real.sqrt_mul (by norm_num)]
    have : 0 < b ^ 2 := by positivity
    exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith [sq_nonneg a])
  rw [mul_div_assoc', div_lt_div_iff₀ (Real.sqrt_pos.2 (by positivity)) hp]
  have : 0 < a * a := mul_self_pos.2 ha
  nlinarith

abbrev E2 := EuclideanSpace ℝ (Fin 2)

noncomputable def Sw : E2 ≃ₗᵢ[ℝ] E2 :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 2) 1)

lemma Sw_apply0 (v : E2) : Sw v 0 = v 1 := by
  simp [Sw, LinearIsometryEquiv.piLpCongrLeft_apply]

lemma Sw_apply1 (v : E2) : Sw v 1 = v 0 := by
  simp [Sw, LinearIsometryEquiv.piLpCongrLeft_apply]

lemma mp_Sw : MeasurePreserving (Sw.toHomeomorph.toMeasurableEquiv) (stdGaussian E2) (stdGaussian E2) :=
  ⟨Sw.toHomeomorph.toMeasurableEquiv.measurable, by
    have := stdGaussian_map (E := E2) Sw
    exact this⟩

lemma null_coord (i : Fin 2) : stdGaussian E2 {v | v i = 0} = 0 := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  rw [← map_pi_eq_stdGaussian, Measure.map_apply (by fun_prop)]
  · exact Measure.pi_hyperplane _ i 0
  · exact measurableSet_eq_fun (by fun_prop) measurable_const

end OMA.MO325243

open OMA.MO325243 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_325243.main) := by
  intro h
  have hpos : Md.PosDef := Matrix.posDef_diagonal_iff.2 (by
    intro i; fin_cases i <;> simp)
  obtain ⟨hint, C, hC⟩ := h 2 Md hpos
  have hinv : Md⁻¹ = Matrix.diagonal ![1, 1/2] := by
    apply Matrix.inv_eq_left_inv
    rw [Md, Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hinv] at hC
  have e0 := congrFun (congrFun hC 0) 0
  have e1 := congrFun (congrFun hC 1) 1
  simp [expectation, outerOverNorm, norm_Md] at e0 e1
  set F0 : E2 → ℝ := fun v => v 0 * v 0 / Real.sqrt (v 0 ^ 2 + 4 * v 1 ^ 2) with hF0
  set G : E2 → ℝ := fun v => v 0 * v 0 / Real.sqrt (v 1 ^ 2 + 4 * v 0 ^ 2) with hG
  have hI0 : Integrable F0 (stdGaussian E2) := by
    have := hint 0 0
    simpa [outerOverNorm, norm_Md] using this
  have hI1 : Integrable (fun v : E2 => v 1 * v 1 / Real.sqrt (v 0 ^ 2 + 4 * v 1 ^ 2)) (stdGaussian E2) := by
    have := hint 1 1
    simpa [outerOverNorm, norm_Md] using this
  have hGcomp : G = (fun v : E2 => v 1 * v 1 / Real.sqrt (v 0 ^ 2 + 4 * v 1 ^ 2)) ∘
      Sw.toHomeomorph.toMeasurableEquiv := by
    ext v; simp [hG, Sw_apply0, Sw_apply1]
  have hIG : Integrable G (stdGaussian E2) := by
    rw [hGcomp]
    exact (mp_Sw.integrable_comp_emb Sw.toHomeomorph.toMeasurableEquiv.measurableEmbedding).2 hI1
  have hintG : ∫ v, G v ∂(stdGaussian E2) = C / 2 := by
    rw [hGcomp]
    have := mp_Sw.integral_comp' (fun v : E2 => v 1 * v 1 / Real.sqrt (v 0 ^ 2 + 4 * v 1 ^ 2))
    simp only [Function.comp_apply]
    rw [this]
    linarith
  have hD : ∫ v, (2 * G v - F0 v) ∂(stdGaussian E2) = 0 := by
    rw [integral_sub (hIG.const_mul 2) hI0, integral_const_mul, hintG, e0]; ring
  have hnn : 0 ≤ fun v => 2 * G v - F0 v := fun v => by
    have := key_le (v 0) (v 1)
    simp only [Pi.zero_apply, hG, hF0]; linarith
  have hae := (integral_eq_zero_iff_of_nonneg hnn ((hIG.const_mul 2).sub hI0)).1 hD
  have h0 : ∀ᵐ v ∂(stdGaussian E2), v 0 ≠ 0 := measure_eq_zero_iff_ae_notMem.1 (null_coord 0)
  have h1 : ∀ᵐ v ∂(stdGaussian E2), v 1 ≠ 0 := measure_eq_zero_iff_ae_notMem.1 (null_coord 1)
  obtain ⟨v, hv, hv0, hv1⟩ := (hae.and (h0.and h1)).exists
  have := key_lt (v 0) (v 1) hv0 hv1
  simp only [Pi.zero_apply, hG, hF0] at hv
  linarith
