import Reservations.SiteNeedyLift
import Reservations.SiteNeedyKnot
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Activated cost of a mixed primary with both attachments to final cells
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests SiteRequests.Selection Bands.Region.Schedule Discount HeadSite.Access
open Exterior.Controls.Region (phiBill)
set_option maxHeartbeats 1550000
set_option maxRecDepth 3900
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {a : Fin L.m → ℝ} {C : ChildTrees D} {rx : RationalData x}
  {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
  {i : Fin L.m} {U : Piece (n+1)}
local notation "𝒵" => fundedRequests L p q t l w


def raisedCost (L : D.Schedules hx) (i : Fin L.m) (U : Piece (n+1)) :=
  if unassigned L i U then -0.03635 + 0.98 * farLoss (L.site i) (L.step i) else 0.04575

theorem raised_member (H : (𝒵).Selection) (ha : FarDirections L a)
    (full : ∀ R, (L.localPlan R).Full) (hq : LowDirections L rx q) (hw : WitnessDirections L w)
    (hi : lowOpen L i) (hu : U ∈ (L.step i).ends)
    {j : ℚ} (hj : cutSum x U - 2 = (j:ℝ)) (h0 : 0 ≤ j) (hy : j ≤ Sites.y)
    (hk : ¬keepMate L i) (hj₁ : j < 0.105)
    (hr : bonusRate L rx i U = (Sites.Low.assignedCoeff j:ℝ)) :
    (Sites.Low.memberCredit ((L.localPlan (L.site i)).hasLow (L.step i) U)
        (exactRate L rx i) j:ℝ) - lowBase L rx i U (q i U) +
      (cQ:ℝ)*chi*phiBill (Grid.excess x U) + extraNet rx H a (supplement L rx) i U -
      (Sites.Ss:ℝ)*j + stopSaving L U ≤ raisedCost L i U := by

  rw [raisedCost]
  by_cases hn : unassigned L i U
  case neg =>
    rw [ite_eq_right hn]
    exact (open_selected_member H ha full hq hw hi hu hj h0 hy hr).trans (assigned_demand L rx i hn)
  rw [ite_eq_left hn]
  have h := Bool.eq_false_iff.mp hn
  let B := supplement L rx
  have he := extra_selected rx H a B hu hj h0 hy
  obtain ⟨hf,_,_,_⟩ := Sites.Low.bonus_bounds h0
  have hm := ExtraAttachments.Valid.no_upper rx B hi U
  have hp : (0:ℝ) ≤ B.mate i U := (supplement_bound L rx i U).1
  have hinc : B.inc i U = freeOutput L i U := rfl
  rw [open_extra_net H rx ha hq hw hi U,Sites.Low.memberCredit]
  have hbase : lowBase L rx i U (q i U) = 0 := by
    simp [lowBase,baseLow,lowFixed,lowShortfall,h]
  have ht : freeOutput L i U + B.mate i U ≤
      (𝒵).incoming i U + B.inc i U + B.pair rx i U := by
    rw [hm,hinc]; linarith only [((𝒵).incoming_bounds i U).1]
  have hb := (output_present L i hu hk hn).2.2
  have hg := low_activation H B rx hj h0 hy hr hf (Sites.Low.coeff_le_assigned j)
    (1-Sites.fH) (s := missingAt L i U) ht
    (by rw [Rat.cast_sub,Rat.cast_one,show Sites.fH = fH from rfl]
        linarith only [hp,hb]) (missingAt_nn L i U)
  obtain ⟨h1,h2,_⟩ := low_domain L rx i hi.1
  have ha' := Grid.sc_le (Sites.Low.raised_target h1 h2.le h0 hj₁)
  rw [Rat.cast_add] at ha'
  have hc := Grid.sc_le (by decide +kernel :
    gamma*(1-f)/2+Sites.g₀+5775/100000 - (3/2)*gamma*(1-fH) - 213/10000 ≤ -3635/100000)
  push_cast at hc
  have hd : ((213/10000:ℚ):ℝ) = 0.0213 := by norm_num
  rw [hd] at ha'
  have hn' : (Sites.needy j:ℝ) ≤ 0.1155 :=
    (Rat.cast_le.mpr (min_le_left _ _)).trans_eq (by norm_num)
  rw [ite_eq_right h,hbase]
  rw [Rat.cast_add,Rat.cast_add,Rat.cast_add,Rat.cast_div,Rat.cast_mul,Rat.cast_sub,
    Rat.cast_one,exactRate_cast,Rat.cast_div,show ((2:ℚ):ℝ) = 2 by norm_num,show Sites.γ = gamma from rfl]
  linarith only [he,hg,hn',ha',hc,mul_nonneg gamma_nn hp,
    congrArg (fun z => (gamma:ℝ)*z) hb,
    mul_le_mul_of_nonneg_left (L.valid i).2.2.2 gamma_nn,
    mul_le_mul_of_nonneg_right needy_rates.2.1 (missingAt_nn L i U),missingAt_le L i U]
end Reservations.Assembly
