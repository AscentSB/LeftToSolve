import OMAReductions.R_Grimm_grimm_conjecture_R2

-- Step Grimm.grimm_conjecture.R2.H1: hypothesis H1 of reduction Grimm.grimm_conjecture.R2
-- Credit: @AscentSB
-- The reduction file already proves H1 as distance_lcm_witness (by @tlliuca).

theorem OMA.solution : OMA.R_Grimm_grimm_conjecture_R2.H1 :=
  OMA.R_Grimm_grimm_conjecture_R2.distance_lcm_witness
