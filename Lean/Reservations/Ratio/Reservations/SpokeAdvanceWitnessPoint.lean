import Reservations.SitePaper

/-!
# The physical neighbour of a weak secondary component

One new component and credit below one force every nonprincipal contact
to meet a single final witness. This conclusion applies even to interval
edges of zero fractional weight.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Incidence
set_option maxHeartbeats 1950000
set_option maxRecDepth 6500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {s : Step n}
open Residual
variable {A F U V : Piece n}

theorem weak_contact_point (hs : s ∈ q.steps) (h1 : s.increase R = 1)
    (hw : q.sideCredit s < 1)
    (ha : A ∈ s.rest) (hna : A ∉ s.C) (hu : U ∈ s.ends) (he : R.graph.Adj U A) :
    A ∈ q.allWitnesses.chosen s \ s.C := by
  have hf := (q.allWitnesses.credit_weak hs (by omega) hw).1
  have hh := cluster_self R.graph ha
  have hd : cluster R.graph s.rest A ∈ s.sides R := Step.side_iff.mpr
    ⟨fun eq => hna (eq ▸ hh),mem_image_of_mem _ ha,U,hu,A,hh,he⟩
  have ho : cluster R.graph s.rest A ∈ q.allWitnesses.occupied s := by
    by_contra hn
    exact notMem_empty _ (hf ▸ (show _ ∈ q.allWitnesses.freeSides s from mem_sdiff.mpr ⟨hd,hn⟩))
  exact q.allWitnesses.contact_at_occupied hs ho hh hu he

theorem weak_contact_unique (hs : s ∈ q.steps) (h1 : s.increase R = 1)
    (hw : q.sideCredit s < 1)
    (ha : A ∈ s.rest) (hna : A ∉ s.C) (hu : U ∈ s.ends) (he : R.graph.Adj U A)
    (hf : F ∈ s.rest) (hnf : F ∉ s.C) (hv : V ∈ s.ends) (hf' : R.graph.Adj V F) :
    A = F := by
  have hc : (q.allWitnesses.chosen s \ s.C).card ≤ 1 := by
    have h := q.allWitnesses.occupied_free_count hs
    omega
  exact card_le_one.mp hc A (q.weak_contact_point hs h1 hw ha hna hu he)
    F (q.weak_contact_point hs h1 hw hf hnf hv hf')

/-- On the second member, the mass not reaching the mate, the principal
component or the unique off-principal neighbour cannot be allocated. -/
theorem weak_second_deficit (hx : x ∈ subtourLP n) (hs : s ∈ q.steps)
    (h1 : s.increase R = 1) (hw : q.sideCredit s < 1)
    (hf : F ∈ s.rest) (hnf : F ∉ s.C) (hf' : R.graph.Adj s.V F) :
    (s.trial x).b + mateDifference x s - R.link s.V F ≤ q.deficit s - q.allocated s := by
  have hu : s.U ∈ s.ends := mem_insert_self ..
  have hv : s.V ∈ s.ends := mem_insert_of_mem (mem_singleton_self _)
  have ha := q.allocation_with_final hx hs
  unfold future load at ha
  rw [sum_add_distrib,← sum_sdiff (q.selected s hs).toAvailable.C_sub (f := R.link s.V)] at ha
  have he : (∑ B ∈ s.rest \ s.C, R.link s.V B) = R.link s.V F := by
    refine sum_eq_single_of_mem F (mem_sdiff.mpr ⟨hf,hnf⟩) ?_
    intro B hB hne
    obtain ⟨hb,hnb⟩ := mem_sdiff.mp hB
    exact R.link_zero fun h => hne (q.weak_contact_unique hs h1 hw hb hnb hv h hf hnf hv hf')
  rw [he] at ha
  rw [deficit,ite_eq_right (by omega : s.increase R ≠ 0),mateDifference]
  linarith only [ha,q.room hx hs hu,q.principal_links hx hs hv,
    ((q.selected s hs).site_terms hx).2.2,R.outer_nn hx s.U,q.prior_nn hx s s.U]

end Reservations.Bands.Region.Schedule
