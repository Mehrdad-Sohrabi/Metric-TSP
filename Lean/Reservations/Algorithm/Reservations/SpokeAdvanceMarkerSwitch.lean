import Reservations.SpokeAdvanceMarkerChoice
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! Choose an orientation with no disjoint insertions on the right. -/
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

namespace Switch
variable (B : Selection W) (full : ∀ R, (L.localPlan R).Full)
theorem constrained (either : ∀ j, (B.family full).Crossing j ∨ (Rotation.family B full).Crossing j) :
    ∃ F ⊆ B.sites, (∀ j, (B.family full).Crossing j → B.pick j ∉ F) ∧ ∀ j, (Orient.layout B full F).Crossing j := by
  refine ⟨reversals B full,?_,?_,?_⟩
  · intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact B.mem _
  · intro j good hit
    obtain ⟨l,hl,eq⟩ := mem_image.mp hit
    exact (mem_filter.mp hl).2 ((B.reverse.injective eq).symm ▸ good)
  intro j
  by_cases ok : (B.family full).Crossing j
  · refine ordinary B full _ j ?_ ok
    intro h
    obtain ⟨l,hl,eq⟩ := mem_image.mp h
    exact (mem_filter.mp hl).2 ((B.reverse.injective eq).symm ▸ ok)
  exact swapped B full _ j (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,ok⟩,rfl⟩)
    ((either j).resolve_left ok)


end Switch

namespace Picked
variable {R : Portfolio W S h path} (P : Picked R Aset edge)
    (hT : Bands.Greedy L.priorityKey T) (full : ∀ R, (L.localPlan R).Full)
    (fit : ∀ i ∈ Aset, Exclusive path S i → Route.Fits L i (Route.retained W i h) (path i) (edge i))

include hT fit in
theorem left_cross (j : Fin Aset.card) (solo : Exclusive path S (P.selection.pick j)) :
    (P.selection.family full).Crossing j := by
  let i := P.selection.pick j
  have hi : i ∈ Aset := P.selection.mem j
  let B := R.obs i (P.subset hi)
  have sub := P.prior full j
  have small : ∀ e ∈ (Route.retained W i h).val, e ∈ (P.selection.family full).previous j :=
    fun _ he => sub _ (mem_union_left _ he)
  have hu := joined_mono (end_joined W hT B.plain B.band
    (show L.U i ∈ (L.step i).ends from mem_insert_self ..)) small
  have hv := joined_mono (end_joined W hT B.plain B.band
    (show L.V i ∈ (L.step i).ends from mem_insert_of_mem (mem_singleton_self _))) small
  obtain ⟨X,Y,x,y,p,b,l⟩ := fit i hi solo
  exact P.selection.shores full j hu hv (joined_mono x sub) (joined_mono y sub) p (b _) l

include hT fit in
theorem limited (hn : 2 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1) :
    ∃ F ⊆ Aset, (∀ j, Exclusive path S (P.selection.pick j) → P.selection.pick j ∉ F) ∧
      (∑ l, (Orient.rates P.selection full F).gain l) ≤ tourRoom W := by
  obtain ⟨F,sub,no,ok⟩ := Switch.constrained P.selection full (P.either hT full)
  exact ⟨F,sub,fun j h => no j (P.left_cross hT full fit j h),
    Switch.financed P.selection full F ok sub hn hc unit⟩

end Picked
end Reservations.Assembly.Discount.Cutoff.Marker
#print axioms Reservations.Assembly.Discount.Cutoff.Marker.Picked.limited
