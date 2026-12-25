import CloudJointRefundBlock
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The bypass table is complete at every recorded level. -/

namespace Reservations.Paper.Cable.Mate.Refund
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Grid Assembly.Discount.Cutoff Spokes Flex
set_option maxHeartbeats 1800000
set_option maxRecDepth 10500
open PriorityRefund OldRows SmallCut Paths.Graphic


noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {h : ℝ} {i : Fin L.m} {J : Finset ℤ} {A : ∀ j, Board L j} {hh : h ∈ Set.Ioc 0 0.07204}
  {a : OldRows.Program} {s : OldRows.Sample} {u v : Fin (n+1)} {e : Index}
  {rx : RationalData x} {b : Due.Trial} {Y : Forest}
  {j : ℤ} {f : Edge L} {D : Finset (Piece (n+1))} {w : Due.Entry}
attribute [local irreducible] Assembly.Discount.levels Assembly.Discount.activeSpokes
  Due.entries OldRows.sequence OldRows.arranged OldRows.prior time


theorem record_iff (ok : Good W b.1) (st : Due.Stock J A hh (Due.entries b))
    {p : ℚ} (age : d.band s(u,v) = (p:ℝ)) :
    (u.val,v.val) ∈ (((make b Y).2.filter fun z => decide (z.1 = p)).map Prod.snd) ↔
      discard J A h s(u,v) := by
  constructor
  · intro he
    obtain ⟨z,hz,ez⟩ := List.mem_map.mp he
    obtain ⟨hz,_⟩ := List.mem_filter.mp hz
    obtain ⟨w,hw,hz⟩ := List.mem_flatMap.mp hz
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hz
    change g = (u.val,v.val) at ez
    subst g
    obtain ⟨l,hl,f,fit⟩ := st.sound w hw
    obtain ⟨hi,hv⟩ := (A l).P.mem_contacts.mp fit.mem
    obtain ⟨D,hd,hdv⟩ := L.block_of_child ((A l).P.sub _ hi hv)
    obtain ⟨⟨cheap,stage⟩,cross⟩ := (bypassed_iff ok fit hd hdv u v).mp (List.mem_filter.mp hg).2
    exact ⟨f.1,stage,D,hd,⟨l,hl,f.2,hdv,fit.mem,cheap⟩,cross⟩
  rintro ⟨i,stage,D,hd,⟨l,hl,V,hdv,cont,cheap⟩,cross⟩
  obtain ⟨w,hw,fit⟩ := st.complete l hl (i,V) cont
  have lev : (L.site i).level = l := (A l).level _ ((A l).P.mem_contacts.mp cont).1
  have eq : w.1.1.1 = p := by
    apply Rat.cast_injective (α:=ℝ)
    exact fit.level.trans ((congrArg d.s lev.symm).trans ((L.stage_spec stage).1.1.symm.trans age))
  refine List.mem_map.mpr ⟨(w.1.1.1,(u.val,v.val)),List.mem_filter.mpr
    ⟨List.mem_flatMap.mpr ⟨w,hw,?_⟩,decide_eq_true eq⟩,rfl⟩
  refine List.mem_map.mpr ⟨(u.val,v.val),List.mem_filter.mpr
    ⟨?_,(bypassed_iff ok fit hd hdv u v).mpr ⟨⟨cheap,stage⟩,cross⟩⟩,rfl⟩
  rw [ok.count]
  exact List.mem_flatMap.mpr ⟨u.val,List.mem_range.mpr u.isLt,
    List.mem_map.mpr ⟨v.val,List.mem_range.mpr v.isLt,rfl⟩⟩

theorem ready_spec (ok : Good W b.1) (hc : IsMetric c)
    (full : ∀ R, (L.localPlan R).Full) (hh : h ∈ Set.Ioc 0 0.07204)
    (sim : Due.Simulates d (Assembly.Discount.levels L rx) h b.2)
    (listed : Listed (Assembly.Discount.levels L rx) (board L rx full) hh Y) :
    Ready W rx (board L rx full) hh (make b Y) := by
  refine ⟨ok,sim,listed,?_⟩
  intro j _ p hp u v he
  have age := (mem_filter.mp he).2.1.trans hp.symm
  have rev : d.band s(v,u) = (p:ℝ) := by rw [Sym2.eq_swap];exact age
  have st := Due.entries_spec ok hc full hh sim
  have a := record_iff (Y:=Y) ok st age
  have r := record_iff (Y:=Y) ok st rev
  rw [mirror,List.mem_append,a,or_iff_left_iff_imp]
  intro g
  obtain ⟨e,he,eq⟩ := List.mem_map.mp g
  have ep : e = (v.val,u.val) := (congrArg Prod.swap eq)
  rw [ep] at he
  rw [Sym2.eq_swap]
  exact r.mp he
end
end Reservations.Paper.Cable.Mate.Refund
#print axioms Reservations.Paper.Cable.Mate.Refund.ready_spec
