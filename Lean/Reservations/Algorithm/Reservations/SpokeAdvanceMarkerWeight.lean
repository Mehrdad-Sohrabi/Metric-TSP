import Reservations.SpokeAdvanceMarkerOffer
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! The half-count holds with price weights, since overlapping
eligible sets have the same price. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Marker
open Finset Classical
set_option maxHeartbeats 730000
variable {ι α β : Type*} [LinearOrder ι] [DecidableEq α]
  {S : Finset ι} {path : ι → Finset α} {side : ι → α → β}


theorem weighted (C : Colors S path side) (w : ι → ℝ) (positive : ∀ i ∈ S, 0 ≤ w i)
    (equal : ∀ i ∈ S, ∀ j ∈ S, ∀ e ∈ path i, e ∈ path j → w i = w j) :
    ∃ A ⊆ S, (∀ i ∈ A, Adds path S i) ∧ (∑ i ∈ S, w i) ≤ 2 * ∑ i ∈ A, w i := by
  let A := S.filter (Adds path S)
  have sub : A ⊆ S := filter_subset _ _
  refine ⟨A,sub,fun _ hi => (mem_filter.mp hi).2,?_⟩
  let V := S.image w
  rw [← sum_fiberwise_of_maps_to (s:=S) (t:=V) (g:=w) (fun i hi => mem_image_of_mem _ hi),
    ← sum_fiberwise_of_maps_to (s:=A) (t:=V) (g:=w) (fun i hi => mem_image_of_mem _ (sub hi)),
    mul_sum]
  refine sum_le_sum fun x hx => ?_
  obtain ⟨i,hi,wx⟩ := mem_image.mp hx
  have pos : 0 ≤ x := wx ▸ positive _ hi
  let Q := S.filter fun j => w j = x
  have incl : Q ⊆ S := filter_subset _ _
  have Z : Colors Q path side :=
    ⟨fun _ hj => C.both _ (incl hj),fun _ hj _ hk => C.constant _ (incl hj) _ (incl hk)⟩
  obtain ⟨B,inB,added,size⟩ := half Z
  have inside : B ⊆ A.filter (fun j => w j = x) := by
    intro j hj
    obtain ⟨mem,level⟩ := mem_filter.mp (inB hj)
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem,?_⟩,level⟩
    obtain ⟨e,he,no⟩ := added j hj
    refine ⟨e,he,?_⟩
    intro k hk lt shared
    have eq := equal k hk j mem e shared he
    exact no k (mem_filter.mpr ⟨hk,eq.trans level⟩) lt shared
  have counts : Q.card ≤ 2*(A.filter (fun j => w j = x)).card :=
    size.trans (Nat.mul_le_mul_left _ (card_le_card inside))
  have amounts : (Q.card:ℝ) ≤ 2*((A.filter (fun j => w j = x)).card:ℝ) :=
    by exact_mod_cast counts
  have eq (F : Finset ι) :
      (∑ i ∈ F.filter (fun j => w j = x), w i) = ((F.filter (fun j => w j = x)).card:ℝ) * x := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun _ hi => (mem_filter.mp hi).2
  rw [eq S,eq A,← mul_assoc]
  exact mul_le_mul_of_nonneg_right amounts pos

end Reservations.Assembly.Discount.Cutoff.Marker
end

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
end Reservations.Assembly.Discount.Cutoff.Marker
#print axioms Reservations.Assembly.Discount.Cutoff.Marker.Portfolio.weighted_pick
