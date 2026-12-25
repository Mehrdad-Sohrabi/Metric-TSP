import Reservations.SiteFixedPair
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Exact half-excess savings after stopping a selected assignment
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests Bands.Region.Schedule Discount
open Exterior.Controls.Region (phiBill)
set_option maxHeartbeats 1400000
set_option maxRecDepth 4600
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {a : Fin L.m → ℝ} {C : ChildTrees D} {rx : RationalData x}
  {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
local notation "𝒵" => fundedRequests L p q t l w

def stopSaving (L : D.Schedules hx) (U : Piece (n+1)) :=
  if geometricStop L U then (gamma:ℝ)*Grid.excess x U/2 else 0

namespace SiteRequests.Selection
variable {Z : SiteRequests L} (H : Z.Selection)

theorem stop_price (rx : RationalData x) (ha : FarDirections L a)
    {i : Fin L.m} {U : Piece (n+1)} (hu : U ∈ (L.step i).ends) :
    H.suppressedAdd (farPortion L a) i U - H.stoppedAt rx a i U + stopSaving L U ≤
      (gamma:ℝ)*Grid.excess x U/2 + (chi:ℝ)*max 0 (HeadSite.halfExtra (Grid.excess x U)) := by
  have h0 : 0 ≤ Grid.excess x U := by
    rw [HeadPole.child_excess_eq (L.site i) (L.removal_parent i hu)]
    exact (L.site i).child_excess hx (L.removal_parent i hu)
  have hn : (0:ℝ) ≤ chi := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ chi)
  have hs : HeadSite.surcharge (Grid.excess x U) (Z.incoming i U) ≤
      max 0 (HeadSite.halfExtra (Grid.excess x U)) := by
    rw [HeadSite.surcharge]
    split
    · exact le_rfl
    exact le_max_left ..
  have root : Z.rootAdd i U ≤ (gamma:ℝ)*HeadT1.refund x (Fin.last n) U +
      (chi:ℝ)*max 0 (HeadSite.halfExtra (Grid.excess x U)) := by
    rw [rootAdd,HeadT1.refund,headAdd,HeadT1.rootOrRestore]
    split
    · rw [mul_zero,zero_add]; exact mul_nonneg hn (le_max_left ..)
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hs hn)
  have he := H.suppressed_refund ha i hu
  rw [stopSaving]
  split
  next h => linarith only [root,he,H.live_stopped rx a i h]
  have hh : HeadT1.refund x (Fin.last n) U ≤ Grid.excess x U / 2 := by
    rw [HeadT1.refund]
    split
    · exact div_nonneg h0 (by norm_num)
    exact HeadT1.restore_half h0
  linarith only [root,he,H.liveRefund_le a i U,H.stoppedAt_nonneg rx a i U,
    mul_le_mul_of_nonneg_left hh gamma_nn]

theorem stopped_member (rx : RationalData x) (ha : FarDirections L a)
    {i : Fin L.m} {U : Piece (n+1)} (hu : U ∈ (L.step i).ends)
    {j : ℚ} (hj : cutSum x U - 2 = (j:ℝ)) (h0 : 0 ≤ j) (hy : j ≤ Sites.y)
    (hh : (L.localPlan (L.site i)).hasLow (L.step i) U = true)
    {p : ℝ} (hp : p ≤ 1-(L.trial i).z) :
    (Sites.Low.memberCredit true (exactRate L rx i) j:ℝ) - lowBase L rx i U p +
      (cQ:ℝ)*chi*phiBill (Grid.excess x U) + H.suppressedAdd (farPortion L a) i U -
      H.stoppedAt rx a i U - (Sites.Ss:ℝ)*j + stopSaving L U ≤
    activatedLow j p + (Sites.assigned j:ℝ)/2 := by
  have he := H.stop_price rx ha hu
  have hy' : cutSum x U-2 ≤ (y:ℝ) := hj.trans_le (Rat.cast_le.mpr hy)
  obtain ⟨_,hw⟩ := Sites.Low.witness Sites.f j le_rfl (by decide +kernel) h0 hy
  have hp' : p ≤ 1-(exactRate L rx i:ℝ) := by rw [exactRate_cast]; exact hp
  have hprice := assigned_head_cost (j := j) hw.assignedLo hw.assignedHi hp'
  have hf := selected_exterior (Rat.cast_nonneg.mpr h0) (Rat.cast_le.mpr hy)
  rw [halfExterior,baseExterior] at hf
  rw [exactRate_cast] at hprice
  rw [assigned_base_price L rx i U p hh hy',Sites.Low.memberCredit,ite_eq_left rfl,
    Rat.cast_add,Rat.cast_add,Rat.cast_div,show ((2:ℚ):ℝ) = 2 by norm_num,activatedLow]
  rw [endpoint_excess x U hj (Rat.cast_nonneg.mpr h0)] at he ⊢
  linarith only [he,hprice,hf]
end SiteRequests.Selection

def savingPair (L : D.Schedules hx) (i : Fin L.m) :=
  stopSaving L (smallerEnd L i) + stopSaving L (largerEnd L i)

theorem stopped_pending (H : (𝒵).Selection) (ha : FarDirections L a)
    (full : ∀ R, (L.localPlan R).Full) (hq : LowDirections L rx q)
    {i : Fin L.m} (hi : lowPairUsed L i) :
    lowPending L rx i (q i) + memberBill L i + H.suppressedAdd (farPortion L a) i (L.U i) +
      H.suppressedAdd (farPortion L a) i (L.V i) - H.stoppedRefund rx a i -
      lowMembers L rx (smallAssigned L i) i + savingPair L i ≤
        pairActivation L rx i (q i) + selectedColumn L rx i := by
  obtain ⟨hz,h⟩ := hi
  obtain ⟨_,_,hj,hy,hjl,_⟩ := low_domain L rx i hz
  have he : exactLarge L rx i ≤ Sites.y := by
    apply (Rat.cast_le (K:=ℝ)).mp
    rw [exactLarge_cast]
    exact h.1
  have bound {U : Piece (n+1)} (hu : U ∈ (L.step i).ends) : q i U ≤ 1-(L.trial i).z :=
    (low_fixed_at L rx (full _) hz (((hq i).2 hz).1 U hu)).2.2
  have h1 := H.stopped_member rx ha (smallerEnd_spec L i).1
    ((smallerEnd_spec L i).2.trans (exactSmall_cast L rx i).symm) hj hy h.2.1
    (bound (smallerEnd_spec L i).1)
  have h2 := H.stopped_member rx ha (largerEnd_spec L i).1
    ((largerEnd_spec L i).2.trans (exactLarge_cast L rx i).symm) (hj.trans hjl) he h.2.2
    (bound (largerEnd_spec L i).1)
  have hc : lowRequest L rx (smallAssigned L i) (largeAssigned L i) i =
      (Sites.Low.memberCredit true (exactRate L rx i) (exactSmall L rx i):ℝ) +
      (Sites.Low.memberCredit true (exactRate L rx i) (exactLarge L rx i):ℝ) := by
    rw [lowRequest,h.2.1,h.2.2,Sites.Low.required,ite_eq_left he,Rat.cast_add]
  have hm : lowMembers L rx (smallAssigned L i) i =
      (Sites.Ss:ℝ)*exactSmall L rx i + (Sites.Ss:ℝ)*exactLarge L rx i := by
    rw [lowMembers,Sites.Low.partnerPrice,ite_eq_left he,Rat.cast_add,Rat.cast_mul,Rat.cast_mul]
  have hp := ends_permute L i (fun U => lowBase L rx i U (q i U))
  have hh := ends_permute L i (H.suppressedAdd (farPortion L a) i)
  rw [lowPending,hc,hm,memberBill_ordered,pairActivation,selectedColumn,savingPair,H.stopped_split]
  linarith only [h1,h2,hp,hh]
end Reservations.Assembly
