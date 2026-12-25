import Reservations.SiteNextReady
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Routing through the full lower Kruskal prefix

Lower-level removals inside the current region are allowed. Their
reserved tree edges are included in the cheap prefix. On the costly
part of the route, the cutoff condition forces stage zero, so these
edges were already in the original plan's base. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Route
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
set_option maxHeartbeats 1300000
set_option maxRecDepth 4600
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T} {i : Fin L.m}
  {e : Label (n+1)} {h τ : ℝ} {Z A : Piece (n+1)} {u v : Fin (n+1)}

def lifted (_ : Realized L T) (i : Fin L.m) (h : ℝ) :=
  T ∩ L.lowPrefix (splitAt L i h)

theorem apart_lifted (W : Realized L T) (i : Fin L.m) (h : ℝ) (Z : Piece (n+1)) :
    Disjoint (lifted W i h) (eligible W i h Z) :=
  disjoint_left.mpr fun _ a b =>
    (mem_filter.mp (mem_filter.mp (mem_inter.mp a).2).1).2.not_ge (mem_filter.mp b).2

theorem travel_lifted (hT : Bands.Greedy L.priorityKey T)
    (w : Band d (L.site i).level τ)
    (r : (edgeGraph (L.lowPrefix τ)).Reachable u v)
    {E : Labels (n+1)}
    (keep : ∀ a b, (edgeGraph (L.lowPrefix τ)).Reachable u a →
      (edgeGraph (L.lowPrefix τ)).Reachable u b → s(a,b) ∈ L.lowPrefix τ →
        s(a,b) ∈ T → s(a,b) ∈ E) :
    (support E.val).Reachable u v := by
  rw [← hT.prefix_reach _ (L.lowPrefix_down w.pos)] at r
  have both := Bands.propagate_reachable r
    (fun z => (edgeGraph (L.lowPrefix τ)).Reachable u z ∧ (support E.val).Reachable u z)
    ⟨.refl _,.refl _⟩
  refine (both ?_).2
  intro a b ok adj
  obtain ⟨ht,ne⟩ := edgeGraph_adj.mp adj
  obtain ⟨tree,pr⟩ := mem_inter.mp ht
  have qb := ok.1.trans (edgeGraph_adj.mpr ⟨pr,ne⟩).reachable
  exact ⟨qb,ok.2.trans (reach_of_mem (N:=E.val) (keep _ _ ok.1 qb pr tree) rfl)⟩

theorem prefix_lifted (W : Realized L T) (hT : Bands.Greedy L.priorityKey T)
    (hh : h ∈ Set.Ioc 0 0.07204) (_hu : u ∈ (L.site i).P) :
    component (lifted W i h) u = spanAt (L.lowPrefix (splitAt L i h)) u := by
  ext a
  rw [mem_component,spanAt_mem]
  constructor
  · intro p
    exact p.mono (SimpleGraph.fromEdgeSet_mono (fun _ he => (mem_inter.mp he).2))
  intro p
  exact travel_lifted hT (i:=i) (window _ _ hh) p
    (fun _ _ _ _ pr tree => mem_inter.mpr ⟨tree,pr⟩)

theorem end_joined_lifted (W : Realized L T) (hT : Bands.Greedy L.priorityKey T)
    (hh : h ∈ Set.Ioc 0 0.07204) (ha : A ∈ (L.step i).ends) :
    Joined (lifted W i h).val A := by
  intro u hu v hv
  obtain ⟨cell,sub⟩ := L.end_cell ha
  rw [←mem_component,prefix_lifted W hT hh (sub hu),spanAt_mem]
  exact (cell.reach hu hv).mono (edgeGraph_mono (L.lower_prefix ((window _ _ hh).active rfl)))

theorem costly_base (W : Realized L T) (hh : h ∈ Set.Ioc 0 0.07204)
    (pr : e ∈ L.lowPrefix (top L i)) (tree : e ∈ T)
    (high : splitAt L i h ≤ c e) : e ∈ W.plan.G := by
  apply base_edge W tree
  rcases (mem_filter.mp pr).2 with z|band
  · exact z
  have low : d.band e < d.s (L.site i).level := by
    unfold top at band
    rw [d.succ] at band
    exact lt_of_mul_lt_mul_left band (by norm_num)
  exact ((d.band_lt.mp low).not_ge ((window _ _ hh).1.le.trans high)).elim

theorem top_path_lifted (W : Realized L T) (hT : Bands.Greedy L.priorityKey T)
    (hh : h ∈ Set.Ioc 0 0.07204)
    (_hu : u ∈ (L.site i).P) (eq : spanAt (L.lowPrefix (top L i)) u = Z) (hv : v ∈ Z) :
    (support (lifted W i h ∪ eligible W i h Z).val).Reachable u v := by
  have r : (edgeGraph (L.lowPrefix (top L i))).Reachable u v :=
    spanAt_mem.mp (eq.symm ▸ hv)
  refine travel_lifted hT (top_band L i) r ?_
  intro a b ra rb pr tree
  rcases lt_or_ge (c s(a,b)) (splitAt L i h) with lt|ge
  · exact mem_union_left _ (mem_inter.mpr ⟨tree,cheap_sub (window _ _ hh) pr lt⟩)
  refine mem_union_right _ (mem_filter.mpr ⟨mem_inter.mpr ⟨mem_inter.mpr
    ⟨Multiset.mem_toFinset.mpr (costly_base W hh pr tree ge),pr⟩,
      mem_insideEdges.mpr ⟨?_,?_⟩⟩,ge⟩)
  · exact (mem_filter.mp (mem_filter.mp (mem_filter.mp pr).1).1).2
  intro z hz
  rw [←eq,spanAt_mem]
  rcases Sym2.mem_iff.mp hz with rfl|rfl
  · exact ra
  · exact rb

theorem whole_lifted (hf : A ∈ (L.localPlan (L.site i)).final)
    (W : Realized L T) (hT : Bands.Greedy L.priorityKey T)
    (hh : h ∈ Set.Ioc 0 0.07204) (ha : u ∈ A) :
    component (lifted W i h) u = part L (splitAt L i h) A := by
  rw [prefix_lifted W hT hh ((final_cell hf).2 ha)]
  exact (part_eq (window _ _ hh) (i:=i) rfl (final_cell hf).1 ha).symm

end Reservations.Assembly.Discount.Cutoff.Route
#print axioms Reservations.Assembly.Discount.Cutoff.Route.top_path_lifted
