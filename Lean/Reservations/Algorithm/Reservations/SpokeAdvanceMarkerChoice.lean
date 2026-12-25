import Reservations.SpokeAdvanceMarkerTerminal
import Reservations.SpokeAdvanceMarkerWeighted
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! Disjoint insertions can always reserve the left end. For each
such path we remove its terminal edge. Its right shore can own all
right contacts only if the site was already payable by a right match. -/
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

variable {path : Fin L.m → Labels (n+1)} {Aset : Finset (Fin L.m)}
    {edge : Fin L.m → Label (n+1)}

namespace Trace
variable (R : Trace L i h)

theorem left_fit (hT : Bands.Greedy L.priorityKey T) (full : ∀ R, (L.localPlan R).Full)
    (subF : F ⊆ costly W i h) (p : Minimal (Route.retained W i h) F R.p R.q)
    (he : e ∈ F)
    (eq : component (Route.retained W i h ∪ F.erase e) R.q = component (Route.retained W i h) R.q)
    (off : ¬ Own L i (splitAt L i h) (L.V i) R.Y.A) :
    Route.Fits L i (Route.retained W i h) F e := by
  obtain ⟨X,Y,x,y,a,b,l,c⟩ := R.fit hT full subF p he
  refine ⟨X,Y,x,y,c.resolve_right ?_,b,l⟩
  intro all
  apply off
  intro A hA
  obtain ⟨u,hu⟩ := (final_cell (mem_filter.mp hA).2).1.nonempty
  have mem : u ∈ component (Route.retained W i h) R.q := by
    rw [← eq]
    exact mem_component.mpr (y _ (b R.Y R.hq) _ (all _ hA hu))
  have loc : Located L (L.site i).level (splitAt L i h)
      (part L (splitAt L i h) R.Y.A) := ⟨i,R.Y.A,rfl,(mem_filter.mp R.Y.final).2,rfl⟩
  rw [Route.whole (mem_filter.mp R.Y.final).2 R.plain W hT R.band R.hq] at mem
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
      ∀ i ∈ Aset, Exclusive path S i → Route.Fits L i (Route.retained W i h) (path i) (edge i) := by
  obtain ⟨A,sub,adds,le⟩ := refined_weighted (R.colors hT full) L.price
    (fun _ _ => sitePrice_nonneg L _) (fun _ hi _ hj _ => R.overlap hi hj)
  have choose_one : ∀ i ∈ A, ∃ e ∈ path i,
      (∀ j ∈ S, j < i → e ∉ path j) ∧
      (Exclusive path S i → Route.Fits L i (Route.retained W i h) (path i) e) := by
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
end Reservations.Assembly.Discount.Cutoff.Marker
#print axioms Reservations.Assembly.Discount.Cutoff.Marker.Portfolio.oriented_pick
