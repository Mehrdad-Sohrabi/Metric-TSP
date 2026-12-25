import Reservations.SiteSolePartner
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! # Two incoming directions at a sole assigned selected member in §12. -/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests SiteRequests.Selection Bands.Region.Schedule Discount HeadSite.Access
open Exterior.Controls.Region (phiBill)
set_option maxHeartbeats 1700000
set_option maxRecDepth 4300
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {a : Fin L.m → ℝ} {C : ChildTrees D} {rx : RationalData x}
  {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
  {i : Fin L.m} {U : Piece (n+1)} {Z : SiteRequests L}
local notation "𝒵" => fundedRequests L p q t l w


theorem sole_assigned_small (H : (𝒵).Selection)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full) (hq : LowDirections L rx q)
    (hw : WitnessDirections L w) (h : soleOpen L i) (hs : smallAssigned L i = true) :
    (Sites.Pa (exactRate L rx i):ℝ) +
      (Sites.bonus (Sites.Low.assignedCoeff (exactSmall L rx i)) (exactSmall L rx i)
        (1-exactRate L rx i):ℝ) + (Sites.liftAmount (exactSmall L rx i):ℝ) -
      lowBase L rx i (smallerEnd L i) (q i (smallerEnd L i)) +
      (cQ:ℝ)*chi*phiBill (Grid.excess x (smallerEnd L i)) +
      extraNet rx H a (supplement L rx) i (smallerEnd L i) + stopSaving L (smallerEnd L i) +
      (gamma:ℝ)*mateMass L i/2 ≤
        (Sites.Ss:ℝ)*exactSmall L rx i + (gamma:ℝ)*high (L.site i) (L.step i)/2 := by
  let B := supplement L rx
  let U := smallerEnd L i
  obtain ⟨hf,hk,h0,hy,_⟩ := low_domain L rx i h.1
  have hj := (smallerEnd_spec L i).2.trans (exactSmall_cast L rx i).symm
  have hu := (smallerEnd_spec L i).1
  have he := extra_selected rx H a B hu hj h0 hy
  have hr : bonusRate L rx i U = (Sites.Low.assignedCoeff (exactSmall L rx i):ℝ) := by
    rw [bonusRate,ite_eq_right (ExtraAttachments.lowOpen_off (sole_open h)),ite_eq_left h.1,ite_eq_left rfl]
  have hy' : cutSum x U - 2 ≤ (y:ℝ) := hj.trans_le (Rat.cast_le.mpr hy)
  have hm := ExtraAttachments.Valid.no_upper rx B (sole_open h) U
  have ht := (low_fixed_at L rx (full _) h.1 (((hq i).2 h.1).1 U hu)).2.2
  have hv : q i U + mateMass L i ≤ (𝒵).incoming i U + B.inc i U + B.pair rx i U := by
    rw [hm,show B.mate i U = mateMass L i from mate_small rx h]
    exact add_le_add (le_add_of_le_of_nonneg (low_incoming p q t l w h.1 (hy'.trans y_le_plus))
      (freeOutput_bounds L i U).1) le_rfl
  have hs' : 0 ≤ 1-(L.trial i).z-q i U+high (L.site i) (L.step i) :=
    add_nonneg (sub_nonneg.mpr ht) ((L.localPlan _).high_bounds hx (L.in_plan i)).1
  have hpair : 0.37-high (L.site i) (L.step i) ≤ mateMass L i := by
    refine le_trans ?_ (le_max_right ..)
    rw [shortLoss]
    linarith only [h.1,(L.valid i).2.2.1,show (k0:ℝ)+(Column.theta:ℝ) ≤ 0.63 by norm_num [k0,Column.theta]]
  have hg := low_activation H B rx hj h0 hy hr (Sites.Low.bonus_bounds h0).1
    (Sites.Low.coeff_le_assigned _) (1-exactRate L rx i+0.37) hv
    (by rw [Rat.cast_add,Rat.cast_sub,Rat.cast_one,exactRate_cast,show ((0.37:ℚ):ℝ) = 0.37 by norm_num]
        linarith only [hpair]) hs'
  have hb := Grid.sc_le (Sites.Low.bonusUpgrade _ _ hf hk.le h0)
  rw [Rat.cast_add] at hb
  rw [open_extra_net H rx ha hq hw (sole_open h),mate_small rx h,
    assigned_base_price L rx _ _ _ hs hy']
  have ho := mul_nonneg gamma_nn (freeOutput_bounds L i U).1
  dsimp only [B,U] at he hg ho
  linarith only [he,hg,hb,ho]

theorem other_mate (rx : RationalData x) (h : soleOpen L i) (hs : smallAssigned L i = true) :
    (Sites.Low.other (Sites.Low.isMixed true (exactLarge L rx i))
        (exactRate L rx i) (exactSmall L rx i) (exactLarge L rx i):ℝ) -
      (Sites.liftAmount (exactSmall L rx i):ℝ) -
      (gamma:ℝ)*mateMass L i/2 - (gamma:ℝ)*(supplement L rx).mate i (largerEnd L i)/2 ≤
        (gamma:ℝ)*shortLoss L i := by
  have h₁ : 1-(L.trial i).z-shortLoss L i ≤ mateMass L i := le_max_right ..
  have h₂ := mul_le_mul_of_nonneg_left h₁ gamma_nn
  have h₃ := mul_nonneg gamma_nn (shortLoss_nn L i)
  rw [Sites.Low.other,mate_large rx h,lowMixed,hs]
  split
  next hm =>
    rw [Rat.cast_min]
    refine le_trans (sub_le_sub (sub_le_sub (sub_le_sub (min_le_left ..) le_rfl) le_rfl) le_rfl) ?_
    rw [Rat.cast_add,Rat.cast_mul,Rat.cast_sub,Rat.cast_one,exactRate_cast,show Sites.γ = gamma from rfl]
    linarith only [h₂]
  next hm =>
    rw [Rat.cast_min]
    refine le_trans (sub_le_sub (sub_le_sub (sub_le_sub (min_le_left ..) le_rfl) le_rfl) le_rfl) ?_
    rw [Rat.cast_add,Rat.cast_div,Rat.cast_mul,Rat.cast_sub,Rat.cast_one,exactRate_cast,
      show ((2:ℚ):ℝ) = 2 by norm_num,show Sites.γ = gamma from rfl]
    linarith only [h₂,h₃]
end Reservations.Assembly
