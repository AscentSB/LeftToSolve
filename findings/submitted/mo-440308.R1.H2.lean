import OMAReductions.R_mo_440308_R1

open Filter Set Topology

theorem OMA.solution : OMA.R_mo_440308_R1.H2 := by
  intro X _ _ f hfin y hy
  have hF : IsClosed ({z | IsLocalMax f z} \ {y}) := (hfin.subset diff_subset).isClosed
  have hU : ({z | IsLocalMax f z} \ {y})ᶜ ∈ 𝓝 y :=
    hF.isOpen_compl.mem_nhds (by simp)
  have hy' : ∀ᶠ z in 𝓝 y, ∀ᶠ w in 𝓝 z, f w ≤ f y := Filter.Eventually.eventually_nhds hy
  filter_upwards [nhdsWithin_le_nhds (hy'.and hU), self_mem_nhdsWithin] with z hz hzy
  obtain ⟨h1, h2⟩ := hz
  have hle : f z ≤ f y := h1.self_of_nhds
  refine lt_of_le_of_ne hle (fun heq => h2 ⟨?_, hzy⟩)
  show ∀ᶠ w in 𝓝 z, f w ≤ f z
  exact h1.mono (fun w hw => heq ▸ hw)
