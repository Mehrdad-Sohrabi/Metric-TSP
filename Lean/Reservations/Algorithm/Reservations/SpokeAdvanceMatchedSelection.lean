import Reservations.SpokeAdvanceMatchedWires
import Reservations.SpokeAdvanceCutPass
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! Turning the matched original edges into an actual Selection.
The terminal hit by the removed edge identifies its region and price. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Matching
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
open Route
set_option maxHeartbeats 850000
set_option maxRecDepth 7200
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T} {i j : Fin L.m}
  {S : Finset (Fin L.m)} {h : ℝ} {e : Label (n+1)} {u v : Fin (n+1)}
  {a b : Fin L.m → Fin (n+1)} {A K : Piece (n+1)}
variable {edge : Fin L.m → Label (n+1)}

structure Physical (W : Realized L T) (S : Finset (Fin L.m)) (h : ℝ)
    (a b : Fin L.m → Fin (n+1)) (edge : Fin L.m → Label (n+1)) : Prop where
  active : Active L S h
  wire : ∀ i ∈ S, Wire W S h i (a i) (b i)
  pick : Choice (kept W S h) (pool W S h) S a b edge

namespace Physical
variable (P : Physical W S h a b edge)

theorem from_pool (he : e ∈ pool W S h) : e ∈ W.plan.G := by
  obtain ⟨j,_,he⟩ := mem_biUnion.mp he
  exact Route.allowed (mem_union_right _ he)

theorem from_kept (he : e ∈ kept W S h) : e ∈ W.plan.G := by
  obtain ⟨j,_,he⟩ := mem_biUnion.mp he
  exact Multiset.mem_toFinset.mp (mem_inter.mp (mem_inter.mp he).1).1

include P in
theorem location (hi : i ∈ S) :
    Realized.FinalLabel (P:=L) i (edge i) ∧
      L.adjustedUnit i * (1+h) ≤ Windows.clipped d (edge i) := by
  obtain ⟨j,hj,ends,inside,cost,_⟩ := P.active.pool_local (P.pick.pool _ hi)
  obtain ⟨u,hu,term⟩ := P.pick.localEdge i hi
  have inP : u ∈ (L.site i).P := by
    have sub (z : Fin (n+1)) (hz : z ∈ (L.site i).P)
        (he : component (kept W S h) u = component (kept W S h) z) : u ∈ (L.site i).P := by
      have r := mem_component.mp (show u ∈ component (kept W S h) z from
        he ▸ center (kept W S h) u)
      exact prefix_in (window _ _ P.active.band) (P.active.inside hi hz r) hz
    rcases mem_insert.mp term with eq|eq
    · exact sub _ (P.wire i hi).left eq
    exact sub _ (P.wire i hi).right (mem_singleton.mp eq)
  have eq := P.active.common hi hj inP (inside _ hu)
  constructor
  · unfold Realized.FinalLabel
    rw [eq]
    exact ends
  unfold adjustedUnit Bands.Schedules.price
  rw [eq]
  exact cost

def selection : Selection W where
  sites := S
  edge := edge
  inc := P.active.good
  present := fun _ hi => from_pool (P.pick.pool _ hi)
  final := fun _ hi => (P.location hi).1
  distinct := P.pick.distinct

theorem retained_base (full : ∀ R, (L.localPlan R).Full) :
    ∀ e ∈ (kept W S h).val, e ∈ (P.selection.family full).base := by
  intro e he
  have orig := from_kept (show e ∈ kept W S h from he)
  rw [P.selection.split] at orig
  rcases Multiset.mem_add.mp orig with base|disp
  · exact base
  obtain ⟨j,_,rfl⟩ := mem_copies.mp disp
  exact (disjoint_left.mp (P.active.away W) he
    (P.pick.pool _ (P.selection.mem j))).elim

theorem covers (full : ∀ R, (L.localPlan R).Full) {K : Piece (n+1)}
    (avoid : ∀ f ∈ (P.selection.family full).base, f ∉ cutEdges K) :
    ∀ f ∈ pool W S h, f ∈ cutEdges K → ∃ i ∈ S, edge i = f := by
  intro e he hit
  have orig := from_pool he
  rw [P.selection.split] at orig
  rcases Multiset.mem_add.mp orig with base|disp
  · exact (avoid _ base hit).elim
  obtain ⟨j,_,eq⟩ := mem_copies.mp disp
  exact ⟨_,P.selection.mem j,eq⟩

include P in
theorem left_contacts (hi : i ∈ S) (band : ∃ Z, Ready L i h Z) :
    ∀ A ∈ L.finalContactsAt i (L.U i), A ⊆ component (kept W S h) (a i) := by
  obtain ⟨X,_,_,_,_,atX⟩ := (at_bin band).pieces
  intro A hA
  rw [(P.wire _ hi).first X,← atX A hA]
  exact part_contains (window _ _ P.active.band) (mem_filter.mp hA).2

theorem stable (full : ∀ R, (L.localPlan R).Full) (hT : Bands.Greedy L.priorityKey T) :
    (∀ i ∈ S, ∃ Z, Ready L i h Z) → (P.selection.family full).StableLabels := by
  intro band
  intro j
  let i := P.selection.pick j
  have hi : i ∈ S := P.selection.mem j
  have hu := P.active.member_joined W hT hi
    (show L.U i ∈ (L.step i).ends from mem_insert_self ..)
  have y := P.left_contacts hi (band _ hi)
  refine ⟨L.U i,component (kept W S h) (a i),
    joined_mono hu (P.retained_base full),
    joined_mono (Route.joined _ _) (P.retained_base full),?_,fun _ he => final_links y he⟩
  exact anchor_to (P.selection.first full j) (y _ (P.selection.first full j).final)

end Physical
end Reservations.Assembly.Discount.Cutoff.Matching
#print axioms Reservations.Assembly.Discount.Cutoff.Matching.Physical.stable
