import Reservations.SiteHighRates

/-! The exposure left outside all components of a secondary step is bounded by
the unallocated deficit. We keep the tested rate and the tested end's
outside mass in this bound. -/
noncomputable section

namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
set_option maxHeartbeats 1200000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {s : Step n}

theorem remaining_exposure (hx : x ∈ subtourLP n) (hs : s ∈ q.steps)
    (hsec : s.increase R ≠ 0) :
    cutSum x s.V - pairSum x s.V (s.rest.biUnion id) - pairSum x s.U s.V ≤
      q.deficit s - q.allocated s := by
  have sel := q.selected s hs
  have hu : s.U ∈ s.ends := mem_insert_self _ _
  have hv : s.V ∈ s.ends := mem_insert_of_mem (mem_singleton_self _)
  have hm : (∑ B ∈ s.rest, R.link s.V B) ≤ pairSum x s.V (s.rest.biUnion id) := by
    rw [← R.union_mass s.V (s.rest_sub.trans sel.sub)]
    refine sum_le_sum fun B hb => ?_
    have hn : s.V ≠ B := fun e => disjoint_left.mp s.disjoint_ends (e ▸ hv) hb
    have hh := R.link_le hx (sel.sub sel.right) (sel.sub (s.rest_sub hb))
    rw [mass,ite_eq_right hn] at hh
    exact hh
  have ha := q.allocation_with_final hx hs
  rw [future] at ha
  unfold load at ha
  rw [sum_add_distrib] at ha
  rw [deficit,ite_eq_right hsec]
  linarith only [hm,ha,(sel.site_terms hx).2.2,q.room hx hs hu,
    R.outer_nn hx s.U,q.prior_nn hx s s.U]

end Reservations.Bands.Region.Schedule

namespace Reservations.Assembly
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
open Bands.Region.Schedule

variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx)

theorem outside_remaining_strong (i : Fin L.m)
    (hsec : (L.step i).increase (L.site i) ≠ 0) :
    cutSum x (L.V i) - pairSum x (L.V i) ((L.step i).rest.biUnion id) - 1 +
      (L.trial i).b + (L.trial i).z ≤
      (L.localPlan (L.site i)).deficit (L.step i) - (L.localPlan (L.site i)).allocated (L.step i) := by
  have hh := (L.localPlan _).remaining_exposure hx (L.in_plan i) hsec
  change cutSum x (L.V i) - pairSum x (L.V i) ((L.step i).rest.biUnion id) -
      (L.trial i).x ≤ _ at hh
  rw [Incidence.Trial.z]
  linarith only [hh]

theorem outside_remaining (i : Fin L.m)
    (hsec : (L.step i).increase (L.site i) ≠ 0) :
    cutSum x (L.V i) - pairSum x (L.V i) ((L.step i).rest.biUnion id) - 1 ≤
      (L.localPlan (L.site i)).deficit (L.step i) - (L.localPlan (L.site i)).allocated (L.step i) := by
  have hz := Incidence.paperPolicy.nonneg.trans (L.valid i).2.2.2
  linarith only [outside_remaining_strong L i hsec,hz,(L.valid i).2.1]

end Reservations.Assembly
#print axioms Reservations.Assembly.outside_remaining
