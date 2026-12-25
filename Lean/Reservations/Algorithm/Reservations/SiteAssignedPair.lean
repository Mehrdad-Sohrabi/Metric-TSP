import Reservations.SiteLowDirect
import Reservations.SiteSelectedIncome
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Simultaneously assigned low sites with two selected members (§12) -/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests Bands.Region.Schedule
open Exterior.Controls.Region (phiBill)
set_option maxHeartbeats 2750000
set_option maxRecDepth 6500
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) (rx : RationalData x)

theorem ends_permute (i : Fin L.m) (f : Piece (n+1) → ℝ) :
    f (L.U i) + f (L.V i) = f (smallerEnd L i) + f (largerEnd L i) := by
  rw [smallerEnd,largerEnd]
  split
  · rfl
  rw [add_comm]
  rfl

def bothAssigned (i : Fin L.m) : Prop :=
  largeEx L i ≤ (y:ℝ) ∧ smallAssigned L i = true ∧ largeAssigned L i = true

def pairActivation (i : Fin L.m) (q : Piece (n+1) → ℝ) :=
  activatedLow (exactSmall L rx i) (q (smallerEnd L i)) +
    activatedLow (exactLarge L rx i) (q (largerEnd L i))

def pairClearing (i : Fin L.m) :=
  rootHalfExcess x (smallerEnd L i) + rootHalfExcess x (largerEnd L i)

def selectedColumn (i : Fin L.m) :=
  (Sites.assigned (exactSmall L rx i):ℝ)/2 + (Sites.assigned (exactLarge L rx i):ℝ)/2

theorem selectedColumn_upper (i : Fin L.m) : selectedColumn L rx i ≤ 0.0915 := by
  have hl (j : ℚ) : (Sites.assigned j:ℝ) ≤ 0.0915 := by
    rw [Sites.assigned]
    split <;> norm_num
  rw [selectedColumn]
  linarith only [hl (exactSmall L rx i),hl (exactLarge L rx i)]

theorem assigned_pending (Z : SiteRequests L) (i : Fin L.m) (h : bothAssigned L i)
    (hz : (L.trial i).z < (k0:ℝ)) (q : Piece (n+1) → ℝ)
    (hs : q (smallerEnd L i) ≤ 1 - (L.trial i).z)
    (hl : q (largerEnd L i) ≤ 1 - (L.trial i).z) :
    lowPending L rx i q + memberBill L i + Z.headAdd i (L.U i) + Z.headAdd i (L.V i) -
      lowMembers L rx (smallAssigned L i) i ≤
        pairActivation L rx i q + selectedColumn L rx i + pairClearing L i := by
  obtain ⟨_,_,hj,hy,hjl,_⟩ := low_domain L rx i hz
  have he : exactLarge L rx i ≤ Sites.y := by
    apply (Rat.cast_le (K:=ℝ)).mp
    rw [exactLarge_cast]
    exact h.1
  have a := assigned_member_paid L rx Z i (smallerEnd L i)
    ((smallerEnd_spec L i).2.trans (exactSmall_cast L rx i).symm) hj hy h.2.1 hs
  have b := assigned_member_paid L rx Z i (largerEnd L i)
    ((largerEnd_spec L i).2.trans (exactLarge_cast L rx i).symm) (hj.trans hjl) he h.2.2 hl
  have hc : lowRequest L rx (smallAssigned L i) (largeAssigned L i) i =
      (Sites.Low.memberCredit true (exactRate L rx i) (exactSmall L rx i):ℝ) +
      (Sites.Low.memberCredit true (exactRate L rx i) (exactLarge L rx i):ℝ) := by
    rw [lowRequest,h.2.1,h.2.2,Sites.Low.required,ite_eq_left he,Rat.cast_add]
  have hm : lowMembers L rx (smallAssigned L i) i =
      (Sites.Ss:ℝ)*exactSmall L rx i + (Sites.Ss:ℝ)*exactLarge L rx i := by
    rw [lowMembers,Sites.Low.partnerPrice,ite_eq_left he,Rat.cast_add,Rat.cast_mul,Rat.cast_mul]
  have hp := ends_permute L i (fun U => lowBase L rx i U (q U))
  have hh := ends_permute L i (Z.headAdd i)
  rw [lowPending,hc,hm,memberBill_ordered,pairActivation,selectedColumn,pairClearing]
  linarith only [a,b,hp,hh]

variable {L rx} {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ}
  {t l w : Fin L.m → ℝ} {C : ChildTrees D}

theorem assigned_direct_net (H : (fundedRequests L p q t l w).Selection)
    (E : H.plan.Placed C) (full : ∀ R, (L.localPlan R).Full) (hq : LowDirections L rx q)
    {i : Fin L.m} (hz : (L.trial i).z < (k0:ℝ)) (ha : bothAssigned L i) (hd : lowDirect L i) :
    discountedSiteCost L rx p q t l i + (fundedRequests L p q t l w).headNet i - H.fixed E i ≤
      pairActivation L rx i (q i) + pairClearing L i - componentFees L i := by
  have hp {U : Piece (n+1)} (hu : U ∈ (L.step i).ends) : q i U ≤ 1-(L.trial i).z :=
    (low_fixed_at L rx (full _) hz (((hq i).2 hz).1 U hu)).2.2
  have h1 := assigned_pending L rx (fundedRequests L p q t l w) i ha hz (q i)
    (hp (smallerEnd_spec L i).1) (hp (largerEnd_spec L i).1)
  have h2 := low_settlement H E full hq hz
  have h3 := direct_low_credit L rx full i hz hd
  rw [headNet]
  rw [residualLow] at h2
  linarith only [h1,h2,h3,selectedColumn_upper L rx i,unusedFixed_nonneg L i,
    Paths.Global.improvement_nn L i]

end Reservations.Assembly
