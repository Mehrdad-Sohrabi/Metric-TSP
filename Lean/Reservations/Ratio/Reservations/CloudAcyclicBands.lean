import Reservations.PairConstruction

/-! # Realized attachments before the next band

The three parts are already joined in the edges of their Kruskal
prefix. Every edge used is in the before-graph and costs less than
the upper endpoint of the site's band. Higher-level connector
restorations are therefore unnecessary for these three joins. -/
noncomputable section
namespace Reservations.Bands.Schedules.Realized
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : Schedules d hx} {T : Labels n} (W : Realized L T)
  {i : Fin L.m} {e : Label n}

/-- The before-graph restricted to the site's band and all cheaper ones. -/
def bandBefore (i : Fin L.m) : Edges n :=
  (before W.plan.G W.plan.a W.plan.b i).filter fun e => e ∈ d.F ((L.site i).level + 1)

theorem bandBefore_mem (h : e ∈ W.bandBefore i) :
    e ∈ T ∩ d.F ((L.site i).level + 1) := by
  obtain ⟨he,low⟩ := Multiset.mem_filter.mp h
  refine mem_inter.mpr ⟨?_,low⟩
  change e ∈ T.val
  rw [← W.full,Incidence.Plan.full,Multiset.mem_add,Multiset.mem_add]
  rw [before,Multiset.mem_add,Multiset.mem_add] at he
  rcases he with (he|he)|he
  · exact .inl (.inl he)
  · obtain ⟨j,_,eq⟩ := mem_copies.mp he
    exact .inl (.inr (mem_copies.mpr ⟨j,mem_univ _,eq⟩))
  obtain ⟨j,_,eq⟩ := mem_copies.mp he
  exact .inr (mem_copies.mpr ⟨j,mem_univ _,eq⟩)

theorem band_before_reach (hT : Greedy L.priorityKey T) {u v : Fin n}
    (h : (edgeGraph (L.pre i)).Reachable u v) :
    (support (W.bandBefore i)).Reachable u v := by
  rw [← hT.prefix_reach _ (L.pre_down i)] at h
  refine h.mono ?_
  intro u v h
  obtain ⟨h,hne⟩ := edgeGraph_adj.mp h
  obtain ⟨ht,he⟩ := mem_inter.mp h
  have hh : s(u,v) ∈ T.val := ht
  rw [← W.full,Incidence.Plan.full,Multiset.mem_add,Multiset.mem_add] at hh
  rw [support,SimpleGraph.fromEdgeSet_adj]
  refine ⟨?_,hne⟩
  change s(u,v) ∈ W.bandBefore i
  refine Multiset.mem_filter.mpr ⟨?_,L.pre_upper he⟩
  rw [before,Multiset.mem_add,Multiset.mem_add]
  rcases hh with (hh|hh)|hh
  · exact .inl (.inl hh)
  · obtain ⟨j,_,hj⟩ := mem_copies.mp hh
    exact .inl (.inr (mem_copies.mpr ⟨j,mem_Iio.mpr
      (L.index_pre he (hj ▸ (W.mate j).1)),hj⟩))
  obtain ⟨j,_,hj⟩ := mem_copies.mp hh
  exact .inr (mem_copies.mpr ⟨j,mem_Iio.mpr
    (L.index_pre he (hj ▸ (W.second j).1)),hj⟩)

theorem band_parts (hT : Greedy L.priorityKey T) (i : Fin L.m) :
    Joined (W.bandBefore i) (W.plan.U i) ∧ Joined (W.bandBefore i) (W.plan.W i) ∧
      Joined (W.bandBefore i) (W.plan.C i) := by
  rw [W.left,W.right,W.principal]
  refine ⟨fun u hu v hv => W.band_before_reach hT ?_,
    fun u hu v hv => W.band_before_reach hT ?_,
    fun u hu v hv => W.band_before_reach hT ?_⟩
  · exact ((L.U_cell i).reach hu hv).mono (edgeGraph_mono (L.lower_pre i))
  · exact ((L.V_cell i).reach hu hv).mono (edgeGraph_mono (L.lower_pre i))
  · exact L.pre_reach_C hu hv

end Reservations.Bands.Schedules.Realized
#print axioms Reservations.Bands.Schedules.Realized.band_parts
