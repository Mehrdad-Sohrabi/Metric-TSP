import Reservations.CloudAcyclicPick
import Reservations.SpokeAdvanceMarkerTerminal
import Reservations.SpokeAdvanceMarkerWeighted
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Weighted choice of fresh labels in nested regions

Shared costly labels imply equal site prices. This transports the
fresh-label estimate to a weighted one, and leaves a choice of
orientation on the paths with no earlier intersections. -/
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


namespace Portfolio
variable {path : Fin L.m → Labels (n+1)} (R : Portfolio W S h path)
include R in
theorem overlap (hi : i ∈ S) (hj : j ∈ S) (he : e ∈ path i) (hf : e ∈ path j) :
    L.price i = L.price j := by
  have eq := ((R.obs _ hi).shared (R.obs _ hj) (R.sub _ hi he) (R.sub _ hj hf)).1
  unfold Bands.Schedules.price
  rw [eq]

theorem weighted_pick (hT : Bands.Greedy L.priorityKey T) (full : ∀ R, (L.localPlan R).Full) :
    ∃ Aset edge, Picked R Aset edge ∧ (∑ i ∈ S, L.price i) ≤ 2 * ∑ i ∈ Aset, L.price i := by
  obtain ⟨A,sub,adds,le⟩ := weighted (R.colors hT full) L.price
    (fun _ _ => sitePrice_nonneg L _) (fun _ hi _ hj _ => R.overlap hi hj)
  unfold Adds at adds
  choose! edge ok using adds
  exact ⟨A,edge,⟨sub,fun i hi => (ok _ hi).1,fun i hi => (ok _ hi).2⟩,le⟩

end Portfolio
variable {path : Fin L.m → Labels (n+1)} {Aset : Finset (Fin L.m)}
    {edge : Fin L.m → Label (n+1)}

namespace Trace
variable (R : Trace L i h)

theorem left_fit (hT : Bands.Greedy L.priorityKey T) (full : ∀ R, (L.localPlan R).Full)
    (subF : F ⊆ costly W i h) (p : Minimal (Route.lifted W i h) F R.p R.q)
    (he : e ∈ F)
    (eq : component (Route.lifted W i h ∪ F.erase e) R.q = component (Route.lifted W i h) R.q)
    (off : ¬ Own L i (splitAt L i h) (L.V i) R.Y.A) :
    Route.Fits L i (Route.lifted W i h) F e := by
  obtain ⟨X,Y,x,y,a,b,l,c⟩ := R.fit hT full subF p he
  refine ⟨X,Y,x,y,c.resolve_right ?_,b,l⟩
  intro all
  apply off
  intro A hA
  obtain ⟨u,hu⟩ := (final_cell (mem_filter.mp hA).2).1.nonempty
  have mem : u ∈ component (Route.lifted W i h) R.q := by
    rw [← eq]
    exact mem_component.mpr (y _ (b R.Y R.hq) _ (all _ hA hu))
  have loc : Located L (L.site i).level (splitAt L i h)
      (part L (splitAt L i h) R.Y.A) := ⟨i,R.Y.A,rfl,(mem_filter.mp R.Y.final).2,rfl⟩
  rw [Route.whole_lifted (mem_filter.mp R.Y.final).2 W hT R.band R.hq] at mem
  exact shore_eq (window _ _ R.band) loc (mem_image.mpr
    ⟨u,mem,vertex_eq (final_cell (mem_filter.mp hA).2).1 hu⟩)

end Trace

namespace Portfolio
variable (R : Portfolio W S h path)

def Outside : Prop :=
  ∀ i, ∀ hi : i ∈ S, ¬Own L i (splitAt L i h) (L.V i) (R.obs i hi).Y.A

theorem oriented_pick (hT : Bands.Greedy L.priorityKey T) (full : ∀ R, (L.localPlan R).Full)
    (off : R.Outside) :
    ∃ Aset edge, Picked R Aset edge ∧
      (∑ i ∈ S, L.price i) ≤ (∑ i ∈ Aset, (units path S i:ℝ) * L.price i) ∧
      ∀ i ∈ Aset, Exclusive path S i → Route.Fits L i (Route.lifted W i h) (path i) (edge i) := by
  obtain ⟨A,sub,adds,le⟩ := refined_weighted (R.colors hT full) L.price
    (fun _ _ => sitePrice_nonneg L _) (fun _ hi _ hj _ => R.overlap hi hj)
  have choose_one : ∀ i ∈ A, ∃ e ∈ path i,
      (∀ j ∈ S, j < i → e ∉ path j) ∧
      (Exclusive path S i → Route.Fits L i (Route.lifted W i h) (path i) e) := by
    intro i hi
    by_cases solo : Exclusive path S i
    · have hs := sub hi
      obtain ⟨e,he,eq⟩ := (R.min i hs).terminal_edge
      exact ⟨e,he,solo e he,fun _ => (R.obs i hs).left_fit hT full (R.sub i hs)
        (R.min i hs) he eq (off i hs)⟩
    obtain ⟨e,he,no⟩ := adds i hi
    exact ⟨e,he,no,fun h => (solo h).elim⟩
  choose! edge ok using choose_one
  exact ⟨A,edge,⟨sub,fun _ hi => (ok _ hi).1,fun _ hi => (ok _ hi).2.1⟩,le,fun _ hi => (ok _ hi).2.2⟩

end Portfolio

end Reservations.Assembly.Discount.Cutoff.Marker.Lifted
#print axioms Reservations.Assembly.Discount.Cutoff.Marker.Lifted.Portfolio.oriented_pick
