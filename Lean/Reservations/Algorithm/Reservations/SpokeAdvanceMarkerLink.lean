import Reservations.SpokeAdvanceMarkerCount
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! Every edge of a minimal costly path can be displaced. The contact
shore determines the tested end, independently for each fresh edge. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Marker
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
open Route
set_option maxHeartbeats 850000
set_option maxRecDepth 7200
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T} {i j : Fin L.m}
  {S : Finset (Fin L.m)} {h : ℝ} {e : Label (n+1)} {u v : Fin (n+1)}
  {a b : Fin L.m → Fin (n+1)} {A K : Piece (n+1)}
open Bypass
open Matching Spokes.PieceBudget RecursiveTSP.Price.Exposure
open Pivot (costly)
variable {E F : Labels (n+1)} {Z : Piece (n+1)}


def Fit (L : d.Schedules hx) (i : Fin L.m) (G : Labels (n+1)) (e : Label (n+1)) : Prop :=
  ∃ X Y, Joined G.val X ∧ Joined G.val Y ∧
    (∀ Q : L.Anchor i (L.U i) (anchorMass L i), Q.A ⊆ X) ∧
    (∀ Q : L.Anchor i (L.V i) (anchorMass L i), Q.A ⊆ Y) ∧
    Links X Y e ∧ ((∀ A ∈ L.finalContactsAt i (L.U i), A ⊆ X) ∨
      (∀ A ∈ L.finalContactsAt i (L.V i), A ⊆ Y))

namespace Trace
variable (R : Trace L i h)

include R in
theorem absorb (hT : Bands.Greedy L.priorityKey T)
    (hA : A ∈ (L.localPlan (L.site i)).final)
    (inside : A ∈ shores d (L.site i).level (component (Route.retained W i h ∪ F) u)) :
    A ⊆ component (Route.retained W i h ∪ F) u := by
  obtain ⟨v,hv,eq⟩ := mem_image.mp inside
  have ha : v ∈ A := eq ▸ own_vertex d _ _
  have sub : Route.retained W i h ⊆ Route.retained W i h ∪ F := subset_union_left
  have a : A ⊆ component (Route.retained W i h) v := by
    rw [Route.whole hA R.plain W hT R.band ha]
    exact part_contains (window _ _ R.band) hA
  intro z hz
  exact mem_component.mpr ((mem_component.mp hv).trans
    (mem_component.mp (Route.sub sub _ (a hz))))

theorem fit (hT : Bands.Greedy L.priorityKey T) (full : ∀ R, (L.localPlan R).Full)
    (subF : F ⊆ costly W i h) (p : Minimal (Route.retained W i h) F R.p R.q)
    (he : e ∈ F) : Fit L i (Route.retained W i h ∪ F.erase e) e := by
  let G := Route.retained W i h ∪ F.erase e
  let X := component G R.p
  let Y := component G R.q
  have sub : Route.retained W i h ⊆ G := subset_union_left
  have fx := (mem_filter.mp R.X.final).2
  have fy := (mem_filter.mp R.Y.final).2
  have eqX := Route.whole fx R.plain W hT R.band R.hp
  have eqY := Route.whole fy R.plain W hT R.band R.hq
  have path : (support (insert e G).val).Reachable R.p R.q := by
    dsimp only [G]
    rw [←union_insert,insert_erase he]
    exact p.path
  have links := Route.inserted path (p.necessary _ he)
  refine ⟨X,Y,Route.joined _ _,Route.joined _ _,?_,?_,links,?_⟩
  · intro X'
    refine Subset.trans ?_ (Route.sub sub R.p)
    have same : X'.A = R.X.A := (anchor_exists R.good (full _) (mem_insert_self ..)).unique
      ⟨X'.final,X'.heavy⟩ ⟨R.X.final,R.X.heavy⟩
    rw [same,eqX]
    exact part_contains (window _ _ R.band) fx
  · intro Y'
    refine Subset.trans ?_ (Route.sub sub R.q)
    have same : Y'.A = R.Y.A := (anchor_exists R.good (full _)
      (mem_insert_of_mem (mem_singleton_self _))).unique
      ⟨Y'.final,Y'.heavy⟩ ⟨R.Y.final,R.Y.heavy⟩
    rw [same,eqY]
    exact part_contains (window _ _ R.band) fy
  have thin : Route.retained W i h ∪ F ⊆ L.lowPrefix (top L i) :=
    fun _ h => R.in_prefix (union_subset_union (Subset.refl _) subF h)
  by_cases hit : ∃ A ∈ L.finalContactsAt i (L.V i), A ∈ shores d (L.site i).level X
  · obtain ⟨A,hA,inside⟩ := hit
    have thinG : G ⊆ L.lowPrefix (top L i) :=
      (union_subset_union (Subset.refl _) (erase_subset ..)).trans thin
    left
    intro B hB
    exact R.absorb hT (mem_filter.mp hB).2
      (Pivot.lock_component R.good (full _) R.X thinG R.hp hA inside B hB)
  right
  have inX : R.X.A ∈ shores d (L.site i).level (component (Route.retained W i h ∪ F) R.q) :=
    mem_image.mpr ⟨R.p,mem_component.mpr p.path.symm,vertex_eq (final_cell fx).1 R.hp⟩
  have all := Pivot.lock_shore (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_self ..)
    (L.avail i).adj.ne R.Y (Bypass.right R.good (full _) R.Y) thin R.hq R.X.final inX
  intro B hB
  apply R.absorb hT (mem_filter.mp hB).2
  obtain ⟨w,hw,eq⟩ := mem_image.mp (all B hB)
  have wp : w ∈ component (Route.retained W i h ∪ F) R.p :=
    mem_component.mpr (p.path.trans (mem_component.mp hw))
  rcases mem_union.mp (Pivot.erase_split he links wp) with a|b
  · exact (hit ⟨B,hB,mem_image.mpr ⟨_,a,eq⟩⟩).elim
  exact mem_image.mpr ⟨_,b,eq⟩

end Trace
end Reservations.Assembly.Discount.Cutoff.Marker
#print axioms Reservations.Assembly.Discount.Cutoff.Marker.Trace.fit
