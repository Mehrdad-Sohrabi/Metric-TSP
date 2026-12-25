import Reservations.SpokeAdvanceRoutine
import Reservations.SpokeAdvanceCompletion

/-! Restore the physical plan after the ordered forest extension, and
charge only the actual prices of additional omissions. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.PriorityRefund
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Incidence Incidence.Plan Incidence.Plan.Interleaved
set_option maxHeartbeats 2600000
set_option maxRecDepth 9900
variable {n : ℕ} [NeZero n] {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {h : ℝ}
  (J : Finset ℤ) (A : ∀ j, Board L j) (hh : h ∈ Set.Ioc 0 0.07204)
  (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
  (Y : ℤ → Piece n → Labels n) (W : Realized L T)
local notation "ℱ" => family J A hh hc hT
local notation "δ" => Windows.clipped d
local notation "𝑋" => drops J A hh hT W

theorem plan : FinalRefund.RefundPlan J A hh hc hT Y W (𝑋) := by
  refine ⟨?_,fun f off _ => unassigned J A hh hT W off,?_⟩
  · intro e he
    obtain ⟨tree,off,j,_,age,price,_⟩ := drop_info J A hh hT W he
    exact ⟨tree,off,j,age,price⟩
  intro j N Q r ordinary
  refine FinalRefund.lift_extra Q W r _ ordinary ?_
  intro u v gone age st
  obtain ⟨tree,off,l,hl,lev,price,_⟩ := drop_info J A hh hT W gone
  have eq := d.strict_price.injective (lev.symm.trans age)
  subst l
  have ready : s(u,v) ∈ available L h T (discard J A h) j :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨tree,age,price⟩,off⟩
  have iffpath {x y} (path : (support N).Reachable x y) :
      (support N).Reachable u x ↔ (support N).Reachable u y :=
    ⟨fun p => p.trans path,fun p => p.trans path.symm⟩
  refine ((complete A hh hT W (discard J A h) j).choose_spec.2.2.2 _ _ ready ((support N).Reachable u)
    ?_ ?_ ?_).mp (.refl u)
  · intro a b e
    by_cases same : a = b
    · rw [same]
    have eq : spanAt (L.lowPrefix (ceiling d j h)) a = spanAt (L.lowPrefix (ceiling d j h)) b :=
      congrArg compVerts (SimpleGraph.ConnectedComponent.sound (edgeGraph_adj.mpr ⟨e,same⟩).reachable)
    have left := FinalRefund.below_cutoff Q hl a
    rw [eq] at left
    exact iffpath (left.trans (FinalRefund.below_cutoff Q hl b).symm)
  · exact fun a ha => iffpath (reach_of_mem (Q.spokes hl a ha))
  intro a b hk early
  have allowed := (complete A hh hT W (discard J A h) j).choose_spec.1 hk
  obtain ⟨mem,fixed⟩ := mem_filter.mp allowed
  obtain ⟨tree,band,up⟩ := mem_filter.mp mem
  have edit : s(a,b) ∈ (ℱ).edited Y := by
    by_cases zero : L.stage s(a,b) = 0
    · exact (FinalRefund.high_edited (j:=j) Q.valid (mem_filter.mpr ⟨tree,zero,band,up zero⟩)).1
    exact retained_active Q.valid tree (Nat.pos_of_ne_zero zero)
  apply iffpath
  refine reach_of_mem (ordinary _ tree edit band ((earlier W early).trans st) fixed ?_)
  intro bad
  obtain ⟨_,_,l,_,lev,_,miss⟩ := drop_info J A hh hT W bad
  have eq := d.strict_price.injective (lev.symm.trans band)
  subst l
  exact miss hk

theorem actual (v : Valid (ℱ) Y) :
    exactFee J A hh hc hT Y W v + (∑ e ∈ 𝑋, δ e) ≤ due J A hh hc hT W :=
  FinalRefund.actual_of_plan J A hh hc hT Y W (𝑋) (plan J A hh hc hT Y W) v

end Reservations.Assembly.Discount.Cutoff.PriorityRefund
#print axioms Reservations.Assembly.Discount.Cutoff.PriorityRefund.actual
