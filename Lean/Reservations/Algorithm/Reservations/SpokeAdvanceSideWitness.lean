import Reservations.SpokeAdvanceSideTrial
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Realizing the whole weak secondary credit in one outgoing direction

If the first member is small, a competing trial forces one member to
miss the secondary component. The entire witness load then comes from
the remaining member.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Incidence
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {s : Step n}

theorem first_misses (hx : x ∈ subtourLP n) (full : q.Full) (hs : s ∈ q.steps)
    (h1 : s.increase R = 1) (hz : (s.trial x).z < (Column.k0:ℝ))
    (hu : cutSum x s.U - 2 ≤ (Column.y:ℝ)) :
    MissesSide R s :=
  by_contra fun h => hu.not_gt (q.low_double_large hx full hs h1 hz h)

theorem entire_credit (_hx : x ∈ subtourLP n) (hs : s ∈ q.steps)
    (h1 : s.increase R = 1) (hw : q.sideCredit s < 1) (hm : MissesSide R s)
    (hp : 0 < q.sideCredit s) :
    ∃ U ∈ s.ends, ∃ V ∈ q.final, R.graph.Adj U V ∧ q.sideCredit s ≤ R.link U V := by
  obtain ⟨hf,he,_⟩ := q.allWitnesses.credit_weak hs (by omega) hw
  have hc : q.sideCredit s = ∑ V ∈ q.allWitnesses.chosen s \ s.C, R.load s V :=
    he.trans (q.allWitnesses.supported_sum hs hf)
  have hcard := q.allWitnesses.occupied_free_count hs
  have hn : 0 < (q.allWitnesses.chosen s \ s.C).card := by
    by_contra! h
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero h),sum_empty] at hc
    exact hp.ne hc.symm
  obtain ⟨V,hV⟩ := card_eq_one.mp (show (q.allWitnesses.chosen s \ s.C).card = 1 by omega)
  have hv : V ∈ q.allWitnesses.chosen s \ s.C := by rw [hV]; exact mem_singleton_self _
  have hvf := (q.allWitnesses.valid _ hs V (mem_sdiff.mp hv).1).inFinal
  rw [hV,sum_singleton,load] at hc
  obtain ⟨A,ha,hA⟩ := hm
  have hz := R.link_zero (show ¬R.graph.Adj A V from fun h =>
    (mem_sdiff.mp hv).2 (hA _ (q.after _ hs hvf) h))
  have h : ∃ U ∈ s.ends, q.sideCredit s = R.link U V := by
    rcases mem_insert.mp ha with rfl|h
    · rw [hz,zero_add] at hc
      exact ⟨s.V,mem_insert_of_mem (mem_singleton_self _),hc⟩
    rw [mem_singleton.mp h] at hz
    rw [hz,add_zero] at hc
    exact ⟨s.U,mem_insert_self ..,hc⟩
  obtain ⟨U,hu,hue⟩ := h
  refine ⟨U,hu,V,hvf,?_,hue.le⟩
  by_contra h
  exact hp.ne (hue.trans (R.link_zero h)).symm

end Reservations.Bands.Region.Schedule
