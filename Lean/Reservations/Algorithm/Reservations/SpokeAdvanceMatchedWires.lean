import Reservations.SpokeAdvanceMatchedGreedy
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! Producing a matching of actual terminals from the split components.
Several demands may compete in one top component. They only have to
avoid one another at the split. -/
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

def sockets (L : d.Schedules hx) (h : ℝ) (i : Fin L.m) :=
  (((L.finalContactsAt i (L.U i)).filter fun A =>
      anchorMass L i ≤ (L.site i).link (L.U i) A).image (part L (splitAt L i h))) ∪
    (((L.finalContactsAt i (L.V i)).filter fun A =>
      anchorMass L i ≤ (L.site i).link (L.V i) A).image (part L (splitAt L i h)))

structure Wire (W : Realized L T) (S : Finset (Fin L.m)) (h : ℝ) (i : Fin L.m)
    (a b : Fin (n+1)) : Prop where
  left : a ∈ (L.site i).P
  right : b ∈ (L.site i).P
  path : (support (kept W S h ∪ pool W S h).val).Reachable a b
  split : component (kept W S h) a ≠ component (kept W S h) b
  ends : terminal (kept W S h) (fun _ : Fin L.m => a) (fun _ => b) i ⊆ sockets L h i
  first : ∀ X : L.Anchor i (L.U i) (anchorMass L i),
    component (kept W S h) a = part L (splitAt L i h) X.A
  second : ∀ Y : L.Anchor i (L.V i) (anchorMass L i),
    component (kept W S h) b = part L (splitAt L i h) Y.A
  main : ∀ X : L.Anchor i (L.U i) (anchorMass L i), X.A ⊆ component (kept W S h) a
  mate : ∀ Y : L.Anchor i (L.V i) (anchorMass L i), Y.A ⊆ component (kept W S h) b

namespace Active
variable (R : Active L S h) (W : Realized L T) (hT : Bands.Greedy L.priorityKey T)
include R hT

theorem top_link (hi : i ∈ S) (hu : u ∈ (L.site i).P)
    (eq : spanAt (L.lowPrefix (top L i)) u = chamber L h i) (hv : v ∈ chamber L h i) :
    (support (kept W S h ∪ pool W S h).val).Reachable u v := by
  have r : (edgeGraph (L.lowPrefix (top L i))).Reachable u v :=
    spanAt_mem.mp (eq.symm ▸ hv)
  apply travel W hT (R.ready i hi).plain (top_band L i) hu r
  intro a b ra rb pr tree
  have dia := (mem_filter.mp (mem_filter.mp (mem_filter.mp pr).1).1).2
  rcases lt_or_ge (c s(a,b)) (splitAt L i h) with lt|ge
  · refine mem_union_left _ (mem_biUnion.mpr ⟨i,hi,mem_inter.mpr ⟨mem_inter.mpr
      ⟨Multiset.mem_toFinset.mpr tree,cheap_sub (window _ _ R.band) pr lt⟩,
        mem_insideEdges.mpr ⟨dia,?_⟩⟩⟩)
    intro w hw
    rcases Sym2.mem_iff.mp hw with rfl|rfl
    · exact prefix_in (top_band L i) ra hu
    exact prefix_in (top_band L i) rb hu
  refine mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_inter.mpr ⟨mem_inter.mpr
    ⟨Multiset.mem_toFinset.mpr tree,pr⟩,mem_insideEdges.mpr ⟨dia,?_⟩⟩,ge⟩⟩)
  intro w hw
  rw [←eq,spanAt_mem]
  rcases Sym2.mem_iff.mp hw with rfl|rfl
  · exact ra
  exact rb

theorem wire (full : ∀ R, (L.localPlan R).Full) (hi : i ∈ S) :
    ∃ a b, Wire W S h i a b := by
  obtain ⟨X,Y,ex,ey,sep⟩ := (R.ready i hi).pieces
  have fx := (mem_filter.mp X.final).2
  have fy := (mem_filter.mp Y.final).2
  obtain ⟨a,ha⟩ := (final_cell fx).1.nonempty
  obtain ⟨b,hb⟩ := (final_cell fy).1.nonempty
  have ux := (final_cell fx).2 ha
  have vy := (final_cell fy).2 hb
  have x := R.whole W hT hi fx ha
  have y := R.whole W hT hi fy hb
  have first (X' : L.Anchor i (L.U i) (anchorMass L i)) :
      component (kept W S h) a = part L (splitAt L i h) X'.A := by
    have eq : X'.A = X.A := (anchor_exists (R.good i hi) (full _)
      (mem_insert_self ..)).unique ⟨X'.final,X'.heavy⟩ ⟨X.final,X.heavy⟩
    rw [eq,x]
  have second (Y' : L.Anchor i (L.V i) (anchorMass L i)) :
      component (kept W S h) b = part L (splitAt L i h) Y'.A := by
    have eq : Y'.A = Y.A := (anchor_exists (R.good i hi) (full _)
      (mem_insert_of_mem (mem_singleton_self _))).unique
      ⟨Y'.final,Y'.heavy⟩ ⟨Y.final,Y.heavy⟩
    rw [eq,y]
  refine ⟨a,b,ux,vy,?_,?_,?_,first,second,?_,?_⟩
  · have eq : spanAt (L.lowPrefix (top L i)) a = chamber L h i :=
      (part_eq (top_band L i) (i:=i) rfl (final_cell fx).1 ha).symm.trans ex
    exact R.top_link W hT hi ux eq (ey ▸ part_contains (top_band L i) fy hb)
  · rwa [x,y]
  · simp only [terminal,x,y]
    intro K hk
    rcases mem_insert.mp hk with eq|eq
    · rw [eq]
      exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨X.final,X.heavy⟩))
    rw [mem_singleton.mp eq]
    exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨Y.final,Y.heavy⟩))
  · intro X'
    rw [first X']
    exact part_contains (window _ _ R.band) (mem_filter.mp X'.final).2
  intro Y'
  rw [second Y']
  exact part_contains (window _ _ R.band) (mem_filter.mp Y'.final).2

theorem supply (full : ∀ R, (L.localPlan R).Full)
    (separate : (S : Set (Fin L.m)).PairwiseDisjoint (sockets L h)) :
    ∃ (a b : Fin L.m → Fin (n+1)) (edge : Fin L.m → Label (n+1)),
      (∀ i ∈ S, Wire W S h i (a i) (b i)) ∧
      Choice (kept W S h) (pool W S h) S a b edge := by
  choose! a b ok using fun i (hi : i ∈ S) => R.wire W hT full hi
  have p : Pairs (kept W S h) (pool W S h) S a b := by
    refine ⟨fun i hi => (ok i hi).path,fun i hi => (ok i hi).split,?_⟩
    intro i hi j hj ne
    exact (separate hi hj ne).mono (ok i hi).ends (ok j hj).ends
  obtain ⟨edge,hg⟩ := p.choose
  exact ⟨a,b,edge,ok,hg⟩

end Active
end Reservations.Assembly.Discount.Cutoff.Matching
#print axioms Reservations.Assembly.Discount.Cutoff.Matching.Active.supply
