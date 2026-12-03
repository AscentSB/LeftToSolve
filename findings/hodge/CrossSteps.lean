import OMAReductions.R_wp_hodge_conjecture_R1
import OMAReductions.R_wp_hodge_conjecture_R2

namespace OMA.Hodge_h5

open OMA.S_wp_hodge_conjecture

theorem R1H1_of_R2H1 (h : OMA.R_wp_hodge_conjecture_R2.H1) :
    OMA.R_wp_hodge_conjecture_R1.H1 := by
  intro n d X hX hd c hcX hcS hcC hper
  refine h n d X hX (d - 1) (by omega) c hcX hcS hcC hper ?_
  have hsupp : SmallSupport n (d - 1 + 1) X := by
    rw [show d - 1 + 1 = d by omega]
    exact OMA.R_wp_hodge_conjecture_R2.smoothProj_smallSupport hX
  exact ⟨X, Set.Subset.rfl, hsupp, c, hcX, hcC, 0, fun _ hs => absurd rfl hs, by simp⟩

theorem R1H2_of_R2H1_R2H2 (h1 : OMA.R_wp_hodge_conjecture_R2.H1)
    (h2 : OMA.R_wp_hodge_conjecture_R2.H2) : OMA.R_wp_hodge_conjecture_R1.H2 := by
  intro n d X hX hd c hcX hcS hcC hper
  exact h1 n d X hX 1 (by omega) c hcX hcS hcC hper
    (h2 n d X hX 1 le_rfl (by omega) c hcX hcC)

theorem R1H3_of_R2 (h1 : OMA.R_wp_hodge_conjecture_R2.H1)
    (h2 : OMA.R_wp_hodge_conjecture_R2.H2) (h3 : OMA.R_wp_hodge_conjecture_R2.H3) :
    OMA.R_wp_hodge_conjecture_R1.H3 := by
  intro n d X hX k _ hk c hcX hcS hcC hper
  exact OMA.R_wp_hodge_conjecture_R2.main h1 h2 h3 n d X hX k (by omega) c hcX hcS hcC hper

end OMA.Hodge_h5

#print axioms OMA.Hodge_h5.R1H1_of_R2H1
#print axioms OMA.Hodge_h5.R1H2_of_R2H1_R2H2
