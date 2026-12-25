import Reservations.SpokeAdvanceMarkerPath
import Reservations.SpokeAdvancePivotLink
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! A mandatory third contact determines a cut after deleting its
split piece. The color of an incident edge comes from its other
endpoint, outside the deleted piece. -/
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


structure Trace (L : d.Schedules hx) (i : Fin L.m) (h : ℝ) where
  band : h ∈ Set.Ioc 0 0.07204
  plain : Plain L i
  good : farClass L i
  X : L.Anchor i (L.U i) (anchorMass L i)
  Y : L.Anchor i (L.V i) (anchorMass L i)
  ex : part L (top L i) X.A = chamber L h i
  ey : part L (top L i) Y.A = chamber L h i
  apart : part L (splitAt L i h) X.A ≠ part L (splitAt L i h) Y.A
  p : Fin (n+1)
  q : Fin (n+1)
  hp : p ∈ X.A
  hq : q ∈ Y.A
  Z : Piece (n+1)
  hit : Z ∈ L.finalContactsAt i (L.U i) ∪ L.finalContactsAt i (L.V i)
  first : part L (splitAt L i h) Z ≠ part L (splitAt L i h) X.A
  last : part L (splitAt L i h) Z ≠ part L (splitAt L i h) Y.A

namespace Trace
variable (R : Trace L i h)
include R

theorem loc : Located L (L.site i).level (top L i) (chamber L h i) :=
  ⟨i,R.X.A,rfl,(mem_filter.mp R.X.final).2,R.ex⟩

theorem scene : Scene L i h (chamber L h i) :=
  ⟨R.plain,R.X,R.Y,R.ex,R.ey,R.apart⟩

theorem fin : R.Z ∈ (L.localPlan (L.site i)).final := by
  rcases mem_union.mp R.hit with h|h <;> exact (mem_filter.mp h).2

def deleted := part L (splitAt L i h) R.Z
def openSet := (L.step i).rest.erase R.Z
def graph := remaining (L.site i).graph R.openSet
def sign (u : Fin (n+1)) : Prop :=
  u ∈ chamber L h i ∧ R.graph.Reachable R.Y.A (vertex d (L.site i).level u)

theorem outside (ha : u ∉ R.deleted) : vertex d (L.site i).level u ≠ R.Z :=
  fun e => ha (part_contains (window _ _ R.band) R.fin (e ▸ own_vertex d _ _))

theorem within (hu : u ∈ chamber L h i) (ha : u ∉ R.deleted) :
    vertex d (L.site i).level u ∈ R.openSet := by
  have g := Cutoff.final (top_band L i) (i:=i) rfl (mem_filter.mp R.X.final).2 R.ex
  exact mem_erase.mpr ⟨R.outside ha,(L.localPlan _).after _ (L.in_plan i)
    (g (mem_image_of_mem _ hu))⟩

theorem in_prefix (he : e ∈ Route.retained W i h ∪ costly W i h) :
    e ∈ L.lowPrefix (top L i) := by
  rcases mem_union.mp he with a|b
  · exact Early.prefix_mono L (show splitAt L i h ≤ top L i from (window _ _ R.band).2)
      (mem_inter.mp a).2
  exact (mem_inter.mp (mem_inter.mp (mem_filter.mp b).1).1).2

theorem follows (he : s(u,v) ∈ Route.retained W i h ∪ costly W i h)
    (a : u ∉ R.deleted) (b : v ∉ R.deleted) (s : R.sign u) : R.sign v := by
  by_cases eq : vertex d (L.site i).level u = vertex d (L.site i).level v
  · have inV : v ∈ chamber L h i := by
      have r : (edgeGraph (L.lowPrefix (top L i))).Reachable u v := by
        by_cases same : u = v
        · rw [same] <;> exact .refl _
        exact (edgeGraph_adj.mpr ⟨R.in_prefix he,same⟩).reachable
      exact R.loc.closed _ s.1 _ r
    exact ⟨inV,eq ▸ s.2⟩
  have ne : u ≠ v := fun same => eq (congrArg (vertex d (L.site i).level) same)
  have pr := R.in_prefix he
  have inV := R.loc.closed _ s.1 _ (edgeGraph_adj.mpr ⟨pr,ne⟩).reachable
  have adj : R.graph.Adj (vertex d (L.site i).level u) (vertex d (L.site i).level v) :=
    ⟨⟨eq,s(u,v),mem_inter.mpr ⟨mem_betweenEdges_pair.mpr (.inl
      ⟨own_vertex _ _ _,own_vertex _ _ _⟩),(mem_filter.mp pr).1⟩⟩,
      R.within s.1 a,R.within inV b⟩
  exact ⟨inV,s.2.trans adj.reachable⟩

theorem partition (W : Realized L T) (hT : Bands.Greedy L.priorityKey T) :
    Marker.Partition (Route.retained W i h) (costly W i h) R.deleted R.sign := by
  obtain ⟨z,hz⟩ := (final_cell R.fin).1.nonempty
  have eq : R.deleted = component (Route.retained W i h) z :=
    (Route.whole R.fin R.plain W hT R.band hz).symm
  refine ⟨?_,?_,?_⟩
  · rw [eq]
    exact Route.joined _ _
  · rw [eq]
    intro u hu v hv
    exact mem_component.mpr ((mem_component.mp hu).trans (mem_component.mp hv))
  intro e he
  induction e using Sym2.ind with
  | _ a b =>
    have reverse : s(b,a) ∈ Route.retained W i h ∪ costly W i h := by
      rw [Sym2.eq_swap]
      exact he
    intro u hu h v hv k
    rcases Sym2.mem_iff.mp hu with rfl|rfl <;> rcases Sym2.mem_iff.mp hv with rfl|rfl
    · rfl
    · exact ⟨R.follows he h k,R.follows reverse k h⟩
    · exact ⟨R.follows reverse h k,R.follows he k h⟩
    rfl

theorem extract (W : Realized L T) (hT : Bands.Greedy L.priorityKey T) :
    ∃ D ⊆ costly W i h, Minimal (Route.retained W i h) D R.p R.q := by
  have fx := (mem_filter.mp R.X.final).2
  have fy := (mem_filter.mp R.Y.final).2
  have xeq := Route.whole fx R.plain W hT R.band R.hp
  have yeq := Route.whole fy R.plain W hT R.band R.hq
  have origin : spanAt (L.lowPrefix (top L i)) R.p = chamber L h i :=
    (part_eq (top_band L i) (i:=i) rfl (final_cell fx).1 R.hp).symm.trans R.ex
  have path := top_path W hT R.plain R.band ((final_cell fx).2 R.hp) origin
    (R.ey ▸ part_contains (top_band L i) fy R.hq)
  apply Marker.extract path
  intro r
  apply R.apart
  rw [←xeq,←yeq]
  ext z
  rw [mem_component,mem_component]
  exact ⟨fun y => r.symm.trans y,fun y => r.trans y⟩

end Trace
end Reservations.Assembly.Discount.Cutoff.Marker
#print axioms Reservations.Assembly.Discount.Cutoff.Marker.Trace.partition
