import Reservations.CloudKruskalOmit
import Reservations.CloudAcyclicBatch
import Reservations.CloudJointFlex
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The forest chosen separately in each band supplies both the
test-time paths and the later ordinary replay. -/
noncomputable section
namespace Reservations.Bands.Schedules.Realized
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Spokes Assembly.Discount.Cutoff Incidence Incidence.Plan Incidence.Plan.SiteData
open CableOrder
set_option maxHeartbeats 1900000
set_option maxRecDepth 7700
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T Q : Labels (n+1)} {W : Realized L T} {i : Fin L.m}
  {A B : Finset (Fin L.m)} {ext : Fin L.m → Label (n+1)}
  {e : Label (n+1)} {u v : Fin (n+1)}
  {h : ℝ} {prior other : ℤ → Fin L.m → Labels (n+1)}

theorem omit_congr (W : Realized L T) (ext : Fin L.m → Label (n+1)) (h : ℝ)
    (high : d.s (L.site i).level < d.band e) (agree : ∀ j, i < j → (j ∈ A ↔ j ∈ B))
    (fixed : ∀ j, (L.site i).level < j → prior j = other j) :
    e ∈ W.omit A ext h prior ↔ e ∈ W.omit B ext h other := by
  rw [W.omit_stable ext h prior high agree,«omit»,«omit»,mem_filter,mem_filter]
  apply and_congr_right
  intro _
  apply exists_congr
  intro j
  apply and_congr_right
  intro age
  rw [fixed j (d.strict_price.lt_iff_lt.mp (high.trans_eq age))]

theorem frame_sub : ((T ∩ L.lowPrefix (d.s ((L.site i).level+1))) \
    (Q.filter fun e => d.band e = d.s (L.site i).level)) ∪
    L.cables A ext (L.site i).level ⊆ L.finalFrame T Q A ext i := by
  apply union_subset_union_left
  intro e he
  obtain ⟨t,no⟩ := mem_sdiff.mp he
  by_cases q : e ∈ Q
  · obtain ⟨tree,low⟩ := mem_inter.mp t
    obtain ⟨edge,bound⟩ := mem_filter.mp (mem_filter.mp low).1
    have cheap : c e < d.s (L.site i).level := by
      by_contra! le
      exact no (mem_filter.mpr ⟨q,d.band_eq.mpr ⟨le,bound⟩⟩)
    exact mem_union_left _ (mem_inter.mpr ⟨tree,mem_filter.mpr ⟨edge,cheap⟩⟩)
  exact mem_union_right _ (mem_sdiff.mpr ⟨t,q⟩)

variable (W : Realized L T) (hT : Bands.Greedy L.priorityKey T)
    (hh : h ∈ Set.Ioc 0 0.07204)
    (valid : L.CablesValid A ext) (order : CableOrder L T A ext h prior)
include hT hh valid order

theorem omit_frame : FrameData (T:=T) (W.omit A ext h prior) A ext := by
  refine ⟨valid,?_⟩
  intro e he
  obtain ⟨_,j,age,_⟩ := mem_filter.mp he
  have hit : e ∈ (W.omit A ext h prior).filter (fun f => d.band f = d.s j) :=
    mem_filter.mpr ⟨he,age⟩
  rw [W.omit_at hT hh valid order j] at hit
  have spec := (local_order hT hh valid order j).scan_exchange
  have cond := spec.1 hit
  have nonempty : (subsetAt L A j).Nonempty := by
    by_contra! empty
    have count := spec.2.1
    have pos := card_pos.mpr ⟨e,hit⟩
    generalize dropped (subsetAt L A j) ext (prior j) (T ∩ L.lowPrefix (ceiling d j h))
      (T ∩ L.lowPrefix (d.s (j+1))) = K at pos count
    simp only [empty,card_empty,image_empty,Paths.Graphic.rank,union_empty,sub_self,
      Nat.cast_zero,zero_add] at count
    exact pos.ne' (Nat.cast_eq_zero.mp count.symm)
  obtain ⟨i,hi⟩ := nonempty
  obtain rfl := (mem_filter.mp hi).2.symm
  refine ⟨(CableOrder.expensive hh cond).2.1,i,age,?_⟩
  intro u v eq
  subst e
  exact (W.omit_all hT hh valid order _ (mem_sdiff.mp cond).1).mono (edgeGraph_mono frame_sub)

theorem omit_reach (hi : i ∈ A)
    (r : (edgeGraph (prior (L.site i).level i ∪
      L.cables (A.filter fun k => k < i) ext (L.site i).level)).Reachable u v) :
    (support (L.priorFrame T (W.omit A ext h prior) A ext i).val).Reachable u v := by
  have pres : EndsJoined
      (prior (L.site i).level i ∪ L.cables (A.filter fun k => k < i) ext (L.site i).level).val
      (L.priorFrame T (W.omit A ext h prior) A ext i).val := by
    intro e he u v eq
    subst e
    rcases mem_union.mp (mem_val.mp he) with step|cable
    · exact (W.omit_sim hT hh valid order hi step).mono (edgeGraph_mono frame_sub)
    exact reach_of_mem (mem_val.mpr (mem_union_right _ cable)) rfl
  exact (preserves_of_endsJoined pres).reach r

end Reservations.Bands.Schedules.Realized
#print axioms Reservations.Bands.Schedules.Realized.omit_reach
