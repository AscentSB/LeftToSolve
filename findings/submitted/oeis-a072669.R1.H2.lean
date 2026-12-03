import OMAReductions.R_oeis_a072669_R1

theorem OMA.solution : OMA.R_oeis_a072669_R1.H2 := by
  intro n hn hn2
  have hn1 : ¬ (n + 1).Prime := by
    intro h
    rcases hn.eq_two_or_odd with h0 | h0
    · subst h0; norm_num at hn2
    · rcases h.eq_two_or_odd with h1 | h1
      · have := hn.two_le; omega
      · omega
  have hcount : Nat.count Nat.Prime (n + 2) = Nat.count Nat.Prime n + 1 := by
    have h1 : Nat.count Nat.Prime (n + 1) = Nat.count Nat.Prime n + 1 :=
      Nat.count_succ_eq_succ_count_iff.mpr hn
    have h2 : Nat.count Nat.Prime (n + 2) = Nat.count Nat.Prime (n + 1) :=
      Nat.count_succ_eq_count_iff.mpr hn1
    omega
  refine ⟨Nat.count Nat.Prime n, Nat.nth_count hn, ?_⟩
  rw [← hcount]
  exact Nat.nth_count hn2
