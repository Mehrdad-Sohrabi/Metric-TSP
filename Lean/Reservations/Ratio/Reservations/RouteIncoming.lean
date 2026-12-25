import Reservations.RouteTariff

/-! # An odd exterior count supplies a fully paid endpoint -/
noncomputable section
namespace Reservations.Bands
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual Route Region.Schedule
open RecursiveTSP.Pricing
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R S : Region d}
  {U V W A : Piece n} {e : Label n} {w : Vec n} {G : Edges n}

variable {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  {w₀ w₁ : d.Region → Vec n} {P : d.Region → ℝ} {Y : Finset d.Region} {f : d.Region → Dispatch n}
namespace Schedules

variable {v : Fin n}

def received (f : d.Region → Dispatch n) (R : d.Region) (v : Fin n) :=
  Mark.received (L.markAt R.level) (f R).opening.1 v +
    Mark.received (L.markAt (R.level-1)) (f R).forest.1 v

def income (f : d.Region → Dispatch n) (v : Fin n) := ∑ R, L.received f R v

def markedSet (f : d.Region → Dispatch n) (R : d.Region) := (L.localPlan R).oddAt (f R).actual

theorem received_nn (f : d.Region → Dispatch n) (R : d.Region) (v : Fin n) :
    0 ≤ L.received f R v := add_nonneg (Mark.received_nn (L.mark_nn _) _ _)
      (Mark.received_nn (L.mark_nn _) _ _)

theorem income_nn (f : d.Region → Dispatch n) (v : Fin n) : 0 ≤ L.income f v :=
  sum_nonneg fun _ _ => L.received_nn f _ v

theorem share (f : d.Region → Dispatch n) (R : d.Region) (v : Fin n) :
    L.received f R v ≤ L.income f v :=
  single_le_sum (f := fun S => L.received f S v)
    (fun S _ => L.received_nn f S v) (mem_univ R)

theorem opening_pays (he : e ∈ (f R).opening.1) (hv : v ∈ e) :
    L.markAt R.level v ≤ L.income f v := by
  refine le_trans ?_ (L.share f R v)
  exact le_add_of_le_of_nonneg (Mark.receive (L.mark_nn _) he hv)
    (Mark.received_nn (L.mark_nn _) _ _)

theorem earlier_pays (he : e ∈ (f R).packet.1) (hv : v ∈ e) :
    L.markAt (R.level-1) v ≤ L.income f v := by
  rcases Multiset.mem_add.mp he with h|h
  · exact (L.mark_mono (sub_le_self _ (by norm_num)) v).trans (L.opening_pays h hv)
  exact le_trans (le_add_of_nonneg_of_le (Mark.received_nn (L.mark_nn _) _ _)
    (Mark.receive (L.mark_nn _) h hv)) (L.share f R v)

theorem marked_sub (f : d.Region → Dispatch n) (R : d.Region) :
    L.markedSet f R ⊆ R.children :=
  ((L.localPlan R).oddAt_sub _).trans ((L.localPlan R).ordinary_final.trans
    (L.localPlan R).final_sub)

theorem edge_incoming (h : U ∈ L.markedSet f R) :
    ∃ e ∈ (f R).actual, e ∈ cutEdges U := by
  by_contra! hn
  have h := (mem_filter.mp h).2
  rw [Route.quiet hn] at h
  exact Nat.not_odd_zero h

variable {L}

theorem Collection.paid_vertex (h : L.Collection w₀ w₁ P univ f)
    (hu : U ∈ L.markedSet f R) : ∃ v ∈ U, toll*R.price ≤ L.income f v := by
  obtain ⟨e,he,hc⟩ := L.edge_incoming hu
  obtain ⟨v,hv,hve⟩ : ∃ v ∈ U, v ∈ e := by
    obtain ⟨v,hv,i,_,rfl⟩ := mem_cutEdges_iff''.mp hc
    exact ⟨v,hv,Sym2.mem_iff.mpr (.inl rfl)⟩
  have ho := (mem_filter.mp hu).1
  refine ⟨v,hv,?_⟩
  rcases Multiset.mem_add.mp he with h'|h'
  · obtain ⟨S,hS,h1,ne,h2⟩ := h.trace R (mem_univ _) _ h'
    have lt : R.level < S.level := h1.lt_of_ne (fun eq =>
      (smaller_flat (L.marked_sub _ _ hu) ne eq.ge).no_cross ((h.each S hS).routed.contained h2) hc)
    exact (L.mark_lower (j := S.level-1) (by omega) ho hv).trans (L.earlier_pays h2 hve)
  exact (L.mark_lower le_rfl ho hv).trans (L.opening_pays h' hve)

theorem Collection.paid_total (h : L.Collection w₀ w₁ P univ f) :
    (∑ R, toll*R.price*(L.localPlan R).unpaid (f R).actual) ≤ ∑ v, L.income f v :=
  Contest.count (L.income f) (L.markedSet f) (fun R => toll*R.price) (L.marked_sub f)
    (L.income_nn f) (fun _ _ h' => h.paid_vertex h')

end Schedules

end Reservations.Bands
