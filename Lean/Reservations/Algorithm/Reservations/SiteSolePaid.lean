import Reservations.SiteSoleAssigned
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! # Settlement at a sole assigned selected member in §12. -/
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



theorem sole_assigned_price (H : (𝒵).Selection) (E : H.plan.Placed C)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full) (hq : LowDirections L rx q)
    (hw : WitnessDirections L w) (h : soleOpen L i) (hs : smallAssigned L i = true) :
    extraPrice rx H E a (supplement L rx) i + savingPair L i ≤
      0.005 + singleCap L i + (gamma:ℝ)*shortLoss L i +
        (gamma:ℝ)*high (L.site i) (L.step i)/2 +
        (L.localPlan (L.site i)).sideSurcharge (L.step i) (L.step i).V -
          siteY L L.sideCredit i - unusedFixed L i - lowMargin L rx (smallAssigned L i) i := by
  have h1 := sole_assigned_small H ha full hq hw h hs
  have h2 := sole_partner H ha hq hw h
  have h3 := other_mate rx h hs
  have h4 := ends_permute L i (fun U => lowBase L rx i U (q i U))
  have h5 := ends_permute L i (extraNet rx H a (supplement L rx) i)
  have h6 := low_aggregate H E full hq a (supplement L rx) h.1
  have cap : ((min 0.120 (Sites.γ * (exactSmall L rx i + exactLarge L rx i) / 2):ℚ):ℝ) =
      singleCap L i := by
    rw [singleCap,Rat.cast_min,Rat.cast_div,Rat.cast_mul,Rat.cast_add,exactSmall_cast,
      exactLarge_cast,show ((0.120:ℚ):ℝ) = 0.120 by norm_num,show ((2:ℚ):ℝ) = 2 by norm_num]
    rfl
  rw [residualLow,lowPending,lowRequest,hs,Sites.Low.required,ite_eq_right (sole_large rx h).not_ge,
    ite_eq_left rfl,Sites.Low.assignCredit,Rat.cast_add,Rat.cast_add,cap,Rat.cast_add,Rat.cast_add,
    show ((0.005:ℚ):ℝ) = 0.005 by norm_num,lowMembers,Rat.cast_add,Rat.cast_mul,
    memberBill_ordered] at h6
  rw [hs] at h2
  rw [hs,savingPair]
  linarith only [h1,h2,h3,h4,h5,h6,Paths.Global.improvement_nn L i]

theorem single_cap_paid (L : D.Schedules hx) (i : Fin L.m)
    (hd : mateDifference x (L.step i) ≤ (L.trial i).z) :
    singleCap L i ≤ savingPair L i := by
  rw [singleCap,savingPair,stopSaving,stopSaving,
    ite_eq_left (both_stop L i hd (smallerEnd_spec L i).1),
    ite_eq_left (both_stop L i hd (largerEnd_spec L i).1),
    endpoint_excess x _ (smallerEnd_spec L i).2 (high_small_nn L i),
    endpoint_excess x _ (largerEnd_spec L i).2 (high_large_nn L i)]
  exact (min_le_right ..).trans_eq (by ring)

theorem single_cap_discharge (L : D.Schedules hx) (i : Fin L.m) :
    singleCap L i ≤ savingPair L i + 1.88*mateDifference x (L.step i) := by
  by_cases hd : mateDifference x (L.step i) ≤ (L.trial i).z
  · linarith only [single_cap_paid L i hd,(L.localPlan _).mateDifference_nn (L.in_plan i)]
  linarith only [hd,(L.valid i).2.2.2,show (0.16:ℝ) ≤ f by norm_num [f],savingPair_nonneg L i,
    show singleCap L i ≤ 0.120 from min_le_left ..]

theorem sole_assigned_paid (H : (𝒵).Selection) (E : H.plan.Placed C)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full) (hq : LowDirections L rx q)
    (hw : WitnessDirections L w) (h : soleOpen L i) (hs : smallAssigned L i = true) :
    extraPrice rx H E a (supplement L rx) i + componentFees L i ≤ 0 := by
  have he := sole_assigned_price H E ha full hq hw h hs
  have hu := unusedFixed_nonneg L i
  have hm : 0 ≤ lowMargin L rx (smallAssigned L i) i := by
    linarith only [low_margin_bound L rx i,(L.valid i).2.2.2]
  have h0 := savingPair_nonneg L i
  have hc : singleCap L i ≤ 0.120 := min_le_left ..
  have hh := ((L.localPlan _).high_bounds hx (L.in_plan i)).1
  have hh' := mul_le_mul_of_nonneg_right needy_rates.2.1 hh
  by_cases hp : L.Principal i
  case neg =>
    linarith only [he,hu,hm,h0,hc,hh,hh',secondary_simple L i (full _) (sole_open h) hp,
      (open_scalars L i (sole_open h)).1]
  have hn := (L.localPlan _).primary_no_surcharge hx (full _) (L.in_plan i) h.1 hp
  have hf : componentFees L i = 0 := by
    have hz : (L.step i).increase (L.site i) = 0 := hp
    simp [componentFees,hz]
  have hs₀ := shortLoss_nn L i
  have hγ := mul_le_mul_of_nonneg_right needy_rates.2.1 hs₀
  have ht : high (L.site i) (L.step i) ≤ shortLoss L i :=
    le_add_of_nonneg_left (L.valid i).2.1
  by_cases hd : (L.localPlan (L.site i)).D ≤ 0
  · linarith only [he,hu,hm,h0,hc,hh',hn,hf,hs₀,hγ,ht,zero_simple L i hp hd]
  have hb : 0.005 ≤ unusedFixed L i + 0.03*shortLoss L i := by
    have h' := Grid.sc_le (by decide +kernel : 5/1000 ≤ Sites.σ*Column.theta)
    have h'' := Grid.sc_le (by decide +kernel : Sites.σ ≤ 3/100)
    push_cast at h' h''
    rw [unusedFixed,shortLoss]
    linarith only [h',hh,mul_le_mul_of_nonneg_right h'' (L.valid i).2.1]
  linarith only [he,hb,hm,hh',hn,hf,hs₀,hγ,ht,single_cap_discharge L i,
    primary_simple L i ⟨hp,lt_of_not_ge hd⟩]
end Reservations.Assembly
