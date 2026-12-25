import Reservations.CloudAcyclicMarker
import Reservations.SpokeAdvanceMarkerLink
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Choosing a costly edge at each selected nested site

Each candidate has the required contact geometry after its own
deletion. The chosen label belongs to the original base and cannot
occur in the cheap prefix of an earlier site. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Marker.Lifted
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
open Route
set_option maxHeartbeats 1800000
set_option maxRecDepth 7200
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T} {i j : Fin L.m}
  {S : Finset (Fin L.m)} {h : ℝ} {e : Label (n+1)} {u v : Fin (n+1)}
  {a b : Fin L.m → Fin (n+1)} {A K : Piece (n+1)}
open Bypass
open Matching hiding Scene chamber at_chamber
open Spokes.PieceBudget RecursiveTSP.Price.Exposure
variable {E F : Labels (n+1)} {Z : Piece (n+1)}


namespace Trace
variable (R : Trace L i h)

include R in
theorem absorb (hT : Bands.Greedy L.priorityKey T)
    (hA : A ∈ (L.localPlan (L.site i)).final)
    (inside : A ∈ shores d (L.site i).level (component (Route.lifted W i h ∪ F) u)) :
    A ⊆ component (Route.lifted W i h ∪ F) u := by
  obtain ⟨v,hv,eq⟩ := mem_image.mp inside
  have ha : v ∈ A := eq ▸ own_vertex d _ _
  have sub : Route.lifted W i h ⊆ Route.lifted W i h ∪ F := subset_union_left
  have a : A ⊆ component (Route.lifted W i h) v := by
    rw [Route.whole_lifted hA W hT R.band ha]
    exact part_contains (window _ _ R.band) hA
  intro z hz
  exact mem_component.mpr ((mem_component.mp hv).trans
    (mem_component.mp (Route.sub sub _ (a hz))))

theorem fit (hT : Bands.Greedy L.priorityKey T) (full : ∀ R, (L.localPlan R).Full)
    (subF : F ⊆ costly W i h) (p : Minimal (Route.lifted W i h) F R.p R.q)
    (he : e ∈ F) : Fit L i (Route.lifted W i h ∪ F.erase e) e := by
  let G := Route.lifted W i h ∪ F.erase e
  let X := component G R.p
  let Y := component G R.q
  have sub : Route.lifted W i h ⊆ G := subset_union_left
  have fx := (mem_filter.mp R.X.final).2
  have fy := (mem_filter.mp R.Y.final).2
  have eqX := Route.whole_lifted fx W hT R.band R.hp
  have eqY := Route.whole_lifted fy W hT R.band R.hq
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
  have thin : Route.lifted W i h ∪ F ⊆ L.lowPrefix (top L i) :=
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
  have inX : R.X.A ∈ shores d (L.site i).level (component (Route.lifted W i h ∪ F) R.q) :=
    mem_image.mpr ⟨R.p,mem_component.mpr p.path.symm,vertex_eq (final_cell fx).1 R.hp⟩
  have all := Pivot.lock_shore (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_self ..)
    (L.avail i).adj.ne R.Y (Bypass.right R.good (full _) R.Y) thin R.hq R.X.final inX
  intro B hB
  apply R.absorb hT (mem_filter.mp hB).2
  obtain ⟨w,hw,eq⟩ := mem_image.mp (all B hB)
  have wp : w ∈ component (Route.lifted W i h ∪ F) R.p :=
    mem_component.mpr (p.path.trans (mem_component.mp hw))
  rcases mem_union.mp (Pivot.erase_split he links wp) with a|b
  · exact (hit ⟨B,hB,mem_image.mpr ⟨_,a,eq⟩⟩).elim
  exact mem_image.mpr ⟨_,b,eq⟩

end Trace
variable {path : Fin L.m → Labels (n+1)} {Aset : Finset (Fin L.m)}
    {edge : Fin L.m → Label (n+1)}

structure Picked (R : Portfolio W S h path) (Aset : Finset (Fin L.m))
    (edge : Fin L.m → Label (n+1)) : Prop where
  subset : Aset ⊆ S
  edge_mem : ∀ i ∈ Aset, edge i ∈ path i
  fresh : ∀ i ∈ Aset, ∀ j ∈ S, j < i → edge i ∉ path j

namespace Portfolio
variable (R : Portfolio W S h path)

theorem pick (hT : Bands.Greedy L.priorityKey T) (full : ∀ R, (L.localPlan R).Full) :
    ∃ Aset edge, Picked R Aset edge ∧ S.card ≤ 2*Aset.card := by
  obtain ⟨A,sub,adds,le⟩ := R.count hT full
  unfold Adds at adds
  choose! edge ok using adds
  exact ⟨A,edge,⟨sub,fun i hi => (ok _ hi).1,fun i hi => (ok _ hi).2⟩,le⟩

end Portfolio

namespace Picked
variable {R : Portfolio W S h path} (P : Picked R Aset edge)
    (hT : Bands.Greedy L.priorityKey T) (full : ∀ R, (L.localPlan R).Full)

include P in
theorem costly_mem (hi : i ∈ Aset) : edge i ∈ costly W i h :=
  R.sub _ (P.subset hi) (P.edge_mem _ hi)

def selection : Selection W where
  sites := Aset
  edge := edge
  inc := fun i hi => (R.obs i (P.subset hi)).good
  present := fun i hi => Route.allowed (mem_union_right _ (P.costly_mem hi))
  final := fun i hi => (R.obs i (P.subset hi)).scene.endpoints (P.costly_mem hi)
  distinct := by
    intro i hi j hj eq
    rcases lt_trichotomy i j with lt|r|gt
    · exact (P.fresh _ hj i (P.subset hi) lt (eq ▸ P.edge_mem i hi)).elim
    · exact r
    exact (P.fresh _ hi j (P.subset hj) gt (eq.symm ▸ P.edge_mem j hj)).elim

include P in
theorem above (hi : i ∈ Aset) (hj : j ∈ Aset) (lt : i < j) : edge j ∉ Route.lifted W i h := by
  intro he
  have low : c (edge j) < splitAt L i h := (mem_filter.mp (mem_filter.mp (mem_inter.mp he).2).1).2
  have high : splitAt L j h ≤ c (edge j) := (mem_filter.mp (P.costly_mem hj)).2
  rcases L.rank lt with levels|⟨levels,_⟩
  · have le : d.s ((L.site i).level+1) ≤ d.s (L.site j).level := d.monotone (by omega)
    exact high.not_gt (((low.trans_le (window _ _ (R.obs _ (P.subset hi)).band).2).trans_le le).trans
      (window _ _ (R.obs _ (P.subset hj)).band).1)
  have eq : splitAt L i h = splitAt L j h := by rw [splitAt,levels];rfl
  exact high.not_gt (low.trans_eq eq)

end Picked

end Reservations.Assembly.Discount.Cutoff.Marker.Lifted
#print axioms Reservations.Assembly.Discount.Cutoff.Marker.Lifted.Picked.selection
#print axioms Reservations.Assembly.Discount.Cutoff.Marker.Lifted.Trace.fit
#print axioms Reservations.Assembly.Discount.Cutoff.Marker.Lifted.Portfolio.pick
