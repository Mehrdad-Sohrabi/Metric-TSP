import Reservations.SiteNextTouch
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Distinct simultaneous omissions for all touched components

Select a specific omitted tree label for each touched block. Retain
the actual second attachment whenever the principal block is hit.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Incidence Incidence.Plan Incidence.Plan.Interleaved
open Bands.Region.Step Bands.Residual
set_option maxHeartbeats 1100000
set_option maxRecDepth 4800
variable {n : ℕ} [NeZero n] {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {h : ℝ} {j : ℤ}
  {D E : Finset (Piece n)} {e : Label n} {i : Fin L.m} {V : Piece n}
  (J : Finset ℤ) (A : ∀ j, Board L j)
  (hh : h ∈ Set.Ioc 0 0.07204) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
  (W : Realized L T)

def stepDrops (T : Labels n) (i : Fin L.m) :=
  (omittedLinks J A h T).filter fun e => L.stage e = i.val+1

include hT W in
theorem block_link (hit : D ∈ reachedBlocks (h:=h) J A i) :
    ∃ e ∈ stepDrops (h:=h) J A T i,
      e ∈ cutEdges (D.biUnion id) ∧ (D = (L.step i).C → e = W.plan.b i) := by
  obtain ⟨block,reach⟩ := blocked J A hit
  have add {e : Label n} (inT : e ∈ T) (age : L.stage e = i.val+1)
      (cut : e ∈ cutEdges (D.biUnion id)) : e ∈ stepDrops (h:=h) J A T i :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨inT,i,age,D,block,reach,cut⟩,age⟩
  by_cases same : D = (L.step i).C
  · subst D
    have attach := (Slot.original W i).second
    have cross := block.crosses (show L.V i ∈ (L.step i).ends from
      mem_insert_of_mem (mem_singleton_self _)) attach
    exact ⟨W.plan.b i,add (W.in_tree i).2 (W.second i).1 cross,cross,fun _ => rfl⟩
  obtain ⟨j,_,V,inD,hv,_⟩ := reach
  obtain ⟨hs,_⟩ := (A j).P.mem_contacts.mp hv
  let p := (A j).label (i,V)
  have he := (A j).stage hv
  have cut : p ∈ cutEdges (D.biUnion id) := by
    obtain ⟨first,last,_⟩ := (A j).point_spec hv
    exact mem_cutEdges_pair.mpr (.inl ⟨mem_biUnion.mpr ⟨V,inD,first⟩,
      disjoint_left.mp (block.away ((A j).P.ends _ hs).mem.2) last⟩)
  have bill : p ∈ L.billing (L.topPrice i) i := mem_filter.mpr
    ⟨mem_filter.mpr ⟨cutEdges_subset_edgeFinset'' _ cut,
      (d.band_eq.mp (L.stage_spec he).1.1).2⟩,he⟩
  obtain ⟨a,ha,cut⟩ := block.purchase hT same bill cut
  obtain ⟨old,pay⟩ := mem_inter.mp (mem_filter.mp ha).1
  exact ⟨a,add old (mem_filter.mp pay).2 cut,cut,fun eq => (same eq).elim⟩

include hc hT W in
theorem step_prices (i : Fin L.m) :
    unitAt L i * (reachedBlocks (h:=h) J A i).card +
      (if (L.step i).C ∈ reachedBlocks (h:=h) J A i then
        Windows.clipped d (W.plan.b i) - unitAt L i else 0) ≤
        ∑ e ∈ stepDrops (h:=h) J A T i, Windows.clipped d e := by
  let S := reachedBlocks (h:=h) J A i
  let δ := Windows.clipped d
  choose! e he aux using fun D (hD : D ∈ S) => block_link (h:=h) J A hT W hD
  have sub : S.image e ⊆ stepDrops (h:=h) J A T i := by
    intro a ha
    obtain ⟨D,hD,rfl⟩ := mem_image.mp ha
    exact he D hD
  have inj : Set.InjOn e S := by
    intro D hD E hE eq
    have q : e D ∈ cutEdges (E.biUnion id) := eq.symm ▸ (aux E hE).1
    exact (blocked J A hD).1.unique (blocked J A hE).1
      (mem_filter.mp (he D hD)).2 (aux D hD).1 q
  have b := sum_le_sum_of_subset_of_nonneg (f:=δ) sub
    (fun e _ _ => (hc.nonneg e).trans (d.adjusted_ge _))
  rw [sum_image inj] at b
  have gain : (∑ D ∈ S, (unitAt L i + if D = (L.step i).C then δ (W.plan.b i)-unitAt L i else 0)) ≤
      ∑ D ∈ S, δ (e D) := by
    refine sum_le_sum fun D hD => ?_
    split
    next eq => rw [(aux D hD).2 eq,add_sub_cancel]
    rw [add_zero]
    have band := d.band_eq.mp (L.stage_spec (mem_filter.mp (he D hD)).2).1.1
    exact (d.adjusted_window band.1 band.2).1
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_eq'] at gain
  rw [mul_comm _ (unitAt L i)] at gain
  exact gain.trans b

theorem separate_drops (i j : Fin L.m) (ne : i ≠ j) :
    Disjoint (stepDrops (h:=h) J A T i) (stepDrops (h:=h) J A T j) :=
  disjoint_left.mpr fun _ p q => ne (Fin.ext (Nat.succ.inj
    ((mem_filter.mp p).2.symm.trans (mem_filter.mp q).2)))

include hc in
theorem total_drops (T : Labels n) (U : Finset (Fin L.m)) :
    (∑ i ∈ U, ∑ e ∈ stepDrops (h:=h) J A T i, Windows.clipped d e) ≤
      ∑ e ∈ omittedLinks J A h T, Windows.clipped d e := by
  rw [← sum_biUnion (fun i _ j _ ne => separate_drops J A i j ne)]
  apply sum_le_sum_of_subset_of_nonneg
  · intro e he
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
    exact (mem_filter.mp hi).1
  exact fun e _ _ => (hc.nonneg e).trans (d.adjusted_ge _)

end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.step_prices
#print axioms Reservations.Assembly.Discount.Cutoff.total_drops
