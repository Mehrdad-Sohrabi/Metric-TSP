import Reservations.PathPlayedPrice

/-!
# Claim (path:token), actual blocked witnesses and their carriers

Blocked witnesses are counted once, including when two tests arrive
at the same child. A tracked opening edge joins the two members of
a removed pair and cannot itself block a final child.
-/
noncomputable section
namespace Reservations
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Paths.Global Paths.Graphic Route
set_option maxHeartbeats 3200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Region.Schedule R R.children} {T : Labels q.final.card} {B : q.BlockTrees}

namespace Bands.Region.Schedule.RegionalDirections
variable (A : RegionalDirections B T) (G : Edges n)

def blockedIn (J) := if hj : J ∈ q.cyclic then
  (J ∩ q.ordinary).filter (fun U => ¬Even (crossings U G) ∧
    ((A.blocks J hj).dirs.tests U).Nonempty)
  else ∅

def blockedSites := q.blocks.blocks.biUnion (A.blockedIn G)

theorem in_block (J) : A.blockedIn G J ⊆ J ∩ q.ordinary := by
  rw [blockedIn]
  split
  · exact filter_subset _ _
  exact empty_subset _

theorem blocked_info {U} (hu : U ∈ A.blockedSites G) :
    U ∈ q.ordinary ∧ ¬Even (crossings U G) := by
  obtain ⟨J,hj,h⟩ := mem_biUnion.mp hu
  refine ⟨(mem_inter.mp (A.in_block G J h)).2,?_⟩
  rw [blockedIn] at h
  split at h
  · exact (mem_filter.mp h).2.1
  simp at h

theorem blocked_total :
    (A.regionBill G).blocked = ((A.blockedSites G).card:ℝ) := by
  have hd : (↑q.blocks.blocks : Set _).PairwiseDisjoint (A.blockedIn G) :=
    fun J hj K hk hne => (q.ord_disjoint Subset.rfl hj hk hne).mono (A.in_block G J) (A.in_block G K)
  rw [blockedSites,card_biUnion hd,Nat.cast_sum,regionBill,TestBill.total]
  refine sum_congr rfl fun J _ => ?_
  rw [blockedIn,blockBill]
  by_cases h : J ∈ q.cyclic
  · rw [dite_eq_left h,dite_eq_left h]
    exact (A.blocks J h).dirs.blocked_sum G
  simp [h,TestBill.empty]

end Bands.Region.Schedule.RegionalDirections

namespace Grid.PriceFamily
variable {hx : x ∈ subtourLP n} {L : d.Schedules hx}
  {H : d.Region → Edges n} {T' : Labels n} {W : Schedules.Realized L T'}
  {chords : ∀ R, Labels (L.localPlan R).final.card}
  {P : PriceFamily L (L.quoted chords)} (a : Played P W)

def Played.blocked (R : d.Region) := (a.dirs R).blockedSites (a.pairs.earlier R)

theorem Played.blocked_total :
    a.plan.bill.blocked = ∑ R, R.price*((a.blocked R).card:ℝ) := by
  simp only [Played.plan,path,Blocks.DirectionPlan.bill,TestBill.total,TestBill.scale,
    RegionalDirections.blocked_total,Played.blocked]

theorem PairRun.tracked_quiet (A : PairRun L H) {U : Piece n}
    (hu : U ∈ (L.localPlan R).final) {e} (he : e ∈ A.tracked R) : e ∉ cutEdges U := by
  obtain ⟨s,hs,h⟩ := (A.mark R).mate _ he
  have hv := (L.localPlan R).selected _ hs
  have hU := (L.localPlan R).final_sub hu
  have hn {V} (hy : V ∈ s.ends) : U ≠ V := fun eq =>
    (L.localPlan R).end_not_final hs hy (eq ▸ hu)
  exact absent (R.children_disjoint hU (hv.sub hv.left) (hn s.on_left))
    (R.children_disjoint hU (hv.sub hv.right) (hn s.on_right)) h

end Grid.PriceFamily
end Reservations
