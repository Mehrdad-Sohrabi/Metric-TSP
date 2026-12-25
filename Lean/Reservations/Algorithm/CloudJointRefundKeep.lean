import CloudJointRefundData
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Kept and removed labels of the ordinary tree -/
namespace Reservations.Paper.Cable.Mate.Refund
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Grid Assembly.Discount.Cutoff Spokes Flex
set_option maxHeartbeats 2200000
set_option maxRecDepth 10500
open PriorityRefund OldRows

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {h : ℝ} {i : Fin L.m} {J : Finset ℤ} {A : ∀ j, Board L j} {hh : h ∈ Set.Ioc 0 0.07204}
  {a : OldRows.Program} {s : OldRows.Sample} {u v : Fin (n+1)} {e : Index}

variable {rx : RationalData x} {b : Input}


attribute [local irreducible] Assembly.Discount.levels Assembly.Discount.activeSpokes Assembly.Discount.Cutoff.discard
attribute [local irreducible] OldRows.lower OldRows.sequence current eligible precedes
  Due.limit price Market.vertices keepBase

namespace Ready
variable (ok : Ready W rx A hh b) (hs : At W (OldRows.code L) i s)
    (hj : (L.site i).level ∈ (Assembly.Discount.levels L rx)) (hT : Bands.Greedy L.priorityKey T)

include ok hs hj

theorem contacts_spec : Records (contacts A hh (L.site i).level) (current b.1.2 s) := by
  intro u v
  rw [current,List.mem_flatMap,contacts,mem_image]
  constructor
  · rintro ⟨p,hp,hit⟩
    obtain ⟨hp,act⟩ := List.mem_filter.mp hp
    obtain ⟨j,hj,level,e,he,_,nm⟩ := ok.listed.sound _ hp
    have eq := (level_iff hs level).mp act
    subst j
    exact ⟨e,he,((named_iff nm u v).mp hit).symm⟩
  rintro ⟨e,he,eq⟩
  obtain ⟨p,hp,level,_,nm⟩ := ok.listed.complete _ hj e he
  exact ⟨p,List.mem_filter.mpr ⟨hp,(level_iff hs level).mpr rfl⟩,(named_iff nm u v).mpr eq.symm⟩

include hT

theorem query_spec (ne : u ≠ v) : Records (before W ((Assembly.Discount.levels L rx)) A hh (L.site i).level s(u,v))
    (query b s (u.val,v.val)).2 := by
  have low := Due.simulated_prefix ok.good hh ok.sim (i:=i) rfl hj (price_eq hs) hs
  refine (low.append (ok.contacts_spec hs hj)).append ?_
  intro x y
  rw [List.mem_filter,ok.eligible_spec hs hj hT x y,earlierSet,mem_filter]
  refine and_congr_right fun he => precedes_iff ok.good ne ?_
  have edge := subset_edgeFinset_of_isSpanningTree hT.tree (mem_filter.mp (mem_filter.mp he).1).1
  simpa [TSPGap.edgeFinset] using edge

theorem kept_spec : Records (PriorityRefund.keep ((Assembly.Discount.levels L rx)) A hh hT W (L.site i).level) (kept b s) := by
  intro u v
  rw [kept,List.mem_filter,ok.eligible_spec hs hj hT u v,decision]
  refine and_congr_right fun he => ?_
  have edge := subset_edgeFinset_of_isSpanningTree hT.tree (mem_filter.mp (mem_filter.mp he).1).1
  have ne : u ≠ v := by simpa [TSPGap.edgeFinset] using edge
  let V := (query b s (u.val,v.val)).1
  have len : V.length = n+1 := by simp [V,query,Market.vertices,ok.good.count]
  have reach := prior_connected (valid_before W ((Assembly.Discount.levels L rx)) A hh hT _ _) (ok.query_spec hs hj hT ne) V len u v
  rw [accept,Bool.not_eq_true',←Bool.not_eq_true,List.contains_iff_mem]
  exact not_congr reach

theorem missed_spec : Records (PriorityRefund.total ((Assembly.Discount.levels L rx)) A hh hT W (L.site i).level)
    (missed b s) := by
  intro u v
  rw [missed,keepBase,List.mem_filter,ok.cut_spec hs hj hT u v,
    Bool.not_eq_true',←Bool.not_eq_true,List.contains_iff_mem,ok.kept_spec hs hj hT u v,
    PriorityRefund.total,mem_sdiff]

omit hs hj in
theorem removed_spec : Records (Quotient.removed ((Assembly.Discount.levels L rx)) A hh hT W) (rejects b) := by
  intro u v
  rw [rejects,List.mem_flatMap,Quotient.removed,mem_biUnion]
  obtain ⟨sound,complete⟩ := sites_spec ok.good rx
  constructor
  · rintro ⟨s,hs,m⟩
    obtain ⟨i,hj,atS⟩ := sound _ hs
    exact ⟨_,hj,(ok.missed_spec atS hj hT u v).mp m⟩
  rintro ⟨j,hj,m⟩
  obtain ⟨i,s,hs,rfl,atS⟩ := complete _ hj
  exact ⟨s,hs,(ok.missed_spec atS hj hT u v).mpr m⟩

end Ready
end
end Reservations.Paper.Cable.Mate.Refund
#print axioms Reservations.Paper.Cable.Mate.Refund.Ready.removed_spec
