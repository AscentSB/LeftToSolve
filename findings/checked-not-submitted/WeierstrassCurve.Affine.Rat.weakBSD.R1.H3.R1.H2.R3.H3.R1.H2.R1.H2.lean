import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H3_R1_H2_R1

-- Step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R3.H3.R1.H2.R1.H2: hypothesis H2 of reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R3.H3.R1.H2.R1
-- Credit: @AscentSB

open scoped NumberField

namespace CexH2

/-- The model `y² = x³ + (3/5) x² - (22/25) x - 24/125`, i.e. `y² = x³ - x` after `x ↦ x + 1/5`. -/
def Ecex : WeierstrassCurve.Affine ℚ := ⟨0, 3 / 5, 0, -22 / 25, -24 / 125⟩

lemma Ecex_Δ : Ecex.Δ = 64 := by
  simp [Ecex, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈]
  norm_num

instance : Ecex.IsElliptic := ⟨by rw [Ecex_Δ]; exact isUnit_iff_ne_zero.mpr (by norm_num)⟩

instance fact5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩

lemma no_third_fifth (y : ℤ_[5]) : (5 : ℤ_[5]) * y ≠ 3 := by
  intro h
  have h1 := congrArg (PadicInt.toZMod (p := 5)) h
  rw [map_mul, map_ofNat, map_ofNat] at h1
  revert h1; generalize PadicInt.toZMod y = z; revert z; decide

lemma no_third_fifth' (q : Nat.Primes) [Fact (Nat.Prime (q : ℕ))] (hq : (q : ℕ) = 5) (y : ℤ_[q]) : (5 : ℤ_[q]) * y ≠ 3 := by
  obtain ⟨q, hq'⟩ := q
  simp only at hq
  subst hq
  exact no_third_fifth y

lemma val64 : padicValRat 5 64 = 0 := by
  rw [show (64 : ℚ) = ((64 : ℕ) : ℚ) by norm_num, padicValRat.of_nat]
  simp only [Nat.cast_eq_zero]
  exact padicValNat.eq_zero_of_not_dvd (by norm_num)

lemma not_goodRed (hp : (5 : ℕ).Prime) :
    ¬ WeierstrassCurve.HasGoodReduction
      (((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨5, hp⟩).adicCompletionIntegers ℚ)
      ((Ecex : WeierstrassCurve ℚ).baseChange
        (((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨5, hp⟩).adicCompletion ℚ)) := by
  intro h
  set v := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm ⟨5, hp⟩
  have h' : WeierstrassCurve.HasGoodReduction (v.adicCompletionIntegers ℚ)
      ((Ecex : WeierstrassCurve ℚ).baseChange (v.adicCompletion ℚ)) := h
  have := h'.toIsMinimal
  have hI : WeierstrassCurve.IsIntegral (v.adicCompletionIntegers ℚ)
      ((Ecex : WeierstrassCurve ℚ).baseChange (v.adicCompletion ℚ)) := inferInstance
  obtain ⟨W, hW⟩ := hI.integral
  have ha := congrArg WeierstrassCurve.a₂ hW
  simp [Ecex, WeierstrassCurve.baseChange, WeierstrassCurve.map] at ha
  have h5 : (5 : v.adicCompletionIntegers ℚ) * W.a₂ = 3 := by
    apply Subtype.ext
    rw [Subring.coe_mul, ← ha]
    have h5ne : (5 : v.adicCompletion ℚ) ≠ 0 := by
      rw [← map_ofNat (algebraMap ℚ (v.adicCompletion ℚ)) 5]
      exact (map_ne_zero _).2 (by norm_num)
    have e5 : ((5 : v.adicCompletionIntegers ℚ) : v.adicCompletion ℚ) = 5 := rfl
    have e3 : ((3 : v.adicCompletionIntegers ℚ) : v.adicCompletion ℚ) = 3 := rfl
    rw [e5, e3, mul_div_assoc', mul_div_cancel_left₀ _ h5ne]
  have h6 := congrArg (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v) h5
  rw [map_mul, map_ofNat, map_ofNat] at h6
  have hq : ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ) = 5 := by
    rw [show Rat.HeightOneSpectrum.primesEquiv v = ⟨5, hp⟩ from Equiv.apply_symm_apply _ _]
  have : Fact (Nat.Prime ((Rat.HeightOneSpectrum.primesEquiv v : Nat.Primes) : ℕ)) :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
  exact no_third_fifth' _ hq _ h6

end CexH2

open CexH2 in
theorem OMA.disproof : ¬ (OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H3_R1_H2_R1.H2) := by
  intro h
  exact not_goodRed Nat.prime_five
    (h Ecex Ecex 5 Nat.prime_five (by rw [Ecex_Δ]; exact val64) (by rw [Ecex_Δ]; exact val64)).1
