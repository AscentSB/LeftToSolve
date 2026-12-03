import OMAReductions.R_Erdos1093_erdos_1093_parts_ii_R1_H2_R1

-- Step Erdos1093.erdos_1093.parts.ii.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1093.erdos_1093.parts.ii.R1.H2.R1
-- Credit: @AscentSB

open Erdos1093 Finset Nat

namespace OMA.E1093iiStep

lemma ordered_triple {P : ℕ → Prop} {a b c : ℕ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : P a) (hb : P b) (hc : P c) :
    ∃ i₁ i₂ i₃ : ℕ, i₁ < i₂ ∧ i₂ < i₃ ∧ i₁ ∈ ({a, b, c} : Set ℕ) ∧ i₂ ∈ ({a, b, c} : Set ℕ) ∧
      i₃ ∈ ({a, b, c} : Set ℕ) ∧ P i₁ ∧ P i₂ ∧ P i₃ := by
  rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hac with h2 | h2 <;>
    rcases lt_or_gt_of_ne hbc with h3 | h3
  · exact ⟨a, b, c, h1, h3, by simp, by simp, by simp, ha, hb, hc⟩
  · exact ⟨a, c, b, h2, h3, by simp, by simp, by simp, ha, hc, hb⟩
  · omega
  · exact ⟨c, a, b, h2, h1, by simp, by simp, by simp, hc, ha, hb⟩
  · exact ⟨b, a, c, h1, h2, by simp, by simp, by simp, hb, ha, hc⟩
  · omega
  · exact ⟨b, c, a, h3, h2, by simp, by simp, by simp, hb, hc, ha⟩
  · exact ⟨c, b, a, h3, h1, by simp, by simp, by simp, hc, hb, ha⟩

end OMA.E1093iiStep

theorem OMA.solution : OMA.R_Erdos1093_erdos_1093_parts_ii_R1_H2_R1.H1 := by
  rintro ⟨K, hK⟩
  apply (Finset.range K).finite_toSet.subset
  intro k hk
  obtain ⟨n, hkn, hd, hC⟩ := hk
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra hlt
  push_neg at hlt
  have hpow := OMA.R_Erdos1093_erdos_1093_parts_ii_R1.pow_deficiency_le hkn hC
  have hcube : (n + 1 - k) ^ 3 ≤ k ! :=
    (Nat.pow_le_pow_right (by omega) hd).trans hpow
  unfold deficiency at hd
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.1 hd
  simp only [Finset.mem_filter, Finset.mem_range] at ha hb hc
  obtain ⟨i₁, i₂, i₃, h12, h23, -, -, m3, p1, p2, p3⟩ :=
    OMA.E1093iiStep.ordered_triple (P := fun i => i < k ∧ n - i ∈ smoothNumbers (k + 1))
      hab hac hbc ha hb hc
  apply hK k hlt n hkn hcube hC i₁ i₂ i₃ h12 h23 p3.1
  refine ⟨fun p hp hpd => ?_, fun p hp hpd => ?_, fun p hp hpd => ?_⟩
  · exact Nat.lt_succ_iff.1 ((mem_smoothNumbers'.1 p1.2) p hp hpd)
  · exact Nat.lt_succ_iff.1 ((mem_smoothNumbers'.1 p2.2) p hp hpd)
  · exact Nat.lt_succ_iff.1 ((mem_smoothNumbers'.1 p3.2) p hp hpd)
