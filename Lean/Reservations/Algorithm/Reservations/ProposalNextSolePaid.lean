import Reservations.ProposalNextSole
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Paying sole and reverse low rows with the new table -/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests SiteRequests.Selection Bands.Region.Schedule Discount HeadSite.Access
open Exterior.Controls.Region (phiBill)
set_option maxHeartbeats 3300000
set_option maxRecDepth 7300
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {a : Fin L.m → ℝ} {C : ChildTrees D} {rx : RationalData x}
  {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
  {i : Fin L.m} {U : Piece (n+1)} {Z : SiteRequests L}
local notation "𝒵" => fundedRequests L p q t l w
theorem revised_sole_assigned_price (H : (𝒵).Selection) (E : H.plan.Placed C)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full) (hq : LowDirections L rx q)
    (hw : WitnessDirections L w) (h : soleOpen L i) (hs : smallAssigned L i = true) :
    revisedPrice rx H E a (supplement L rx) i + savingPair L i ≤
      0.005 + singleCap L i + (gamma:ℝ)*shortLoss L i +
        (gamma:ℝ)*high (L.site i) (L.step i)/2 +
        (L.localPlan (L.site i)).sideSurcharge (L.step i) (L.step i).V -
          siteY L L.sideCredit i - unusedFixed L i - lowMargin L rx (smallAssigned L i) i := by
  have h1 := revised_sole_assigned_small H ha full hq hw h hs
  have h2 := sole_partner H ha hq hw h
  have h3 := other_mate rx h hs
  have h4 := ends_permute L i (fun U => lowBase L rx i U (q i U))
  have h5 := ends_permute L i (revisedNet rx H a (supplement L rx) i)
  rw [large_net_eq rx H a (supplement L rx) i h.2.1] at h5
  have h6 := revised_aggregate H E full hq a (supplement L rx) h.1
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

theorem revised_sole_assigned_paid (H : (𝒵).Selection) (E : H.plan.Placed C)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full) (hq : LowDirections L rx q)
    (hw : WitnessDirections L w) (h : soleOpen L i) (hs : smallAssigned L i = true) :
    revisedPrice rx H E a (supplement L rx) i + componentFees L i ≤ 0 := by
  have he := revised_sole_assigned_price H E ha full hq hw h hs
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

theorem revised_sole_two_price (H : (𝒵).Selection) (E : H.plan.Placed C)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full) (hq : LowDirections L rx q)
    (hw : WitnessDirections L w) (h : soleOpen L i) (hs : smallAssigned L i = false) :
    revisedPrice rx H E a (supplement L rx) i + savingPair L i ≤
      soleCharge L i + (L.localPlan (L.site i)).sideSurcharge (L.step i) (L.step i).V -
          siteY L L.sideCredit i - unusedFixed L i - lowMargin L rx (smallAssigned L i) i := by
  have h1 := revised_sole_small_needy H ha hq hw h hs
  have h2 := sole_partner H ha hq hw h
  have h3 := sole_mixed_credit rx h hs
  have h4 := ends_permute L i (fun U => lowBase L rx i U (q i U))
  have h5 := ends_permute L i (revisedNet rx H a (supplement L rx) i)
  rw [large_net_eq rx H a (supplement L rx) i h.2.1] at h5
  have h6 := revised_aggregate H E full hq a (supplement L rx) h.1
  have cap : ((min 0.084 (Sites.γ * (exactSmall L rx i + exactLarge L rx i) / 2):ℚ):ℝ) =
      needyCap L i := by
    rw [needyCap,Rat.cast_min,Rat.cast_div,Rat.cast_mul,Rat.cast_add,exactSmall_cast,
      exactLarge_cast,show ((0.084:ℚ):ℝ) = 0.084 by norm_num,show ((2:ℚ):ℝ) = 2 by norm_num]
    rfl
  rw [residualLow,lowPending,lowRequest,hs,Sites.Low.required,ite_eq_right (sole_large rx h).not_ge,
    ite_eq_right Bool.false_ne_true,Sites.Low.needCredit,Rat.cast_add,Rat.cast_add,Rat.cast_add,
    cap,Rat.cast_add,Rat.cast_div,Rat.cast_mul,Rat.cast_sub,Rat.cast_one,exactRate_cast,
    show ((2:ℚ):ℝ) = 2 by norm_num,show Sites.γ = gamma from rfl,
    lowMembers,Rat.cast_add,Rat.cast_mul,memberBill_ordered] at h6
  have hm := Grid.sc_le (min_le_left Sites.G
    (Sites.G₂credit + Sites.Pb (exactRate L rx i) (exactLarge L rx i)))
  rw [hs] at h2
  rw [show Sites.γ = gamma from rfl] at h3
  rw [hs,savingPair,soleCharge]
  linarith only [h1,h2,h3,h4,h5,h6,hm,Paths.Global.improvement_nn L i]

theorem revised_sole_open_paid (H : (𝒵).Selection) (E : H.plan.Placed C)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full) (hq : LowDirections L rx q)
    (hw : WitnessDirections L w) (h : soleOpen L i) :
    revisedPrice rx H E a (supplement L rx) i + componentFees L i ≤ soleDue L rx i := by
  rw [soleDue]
  by_cases hs : smallAssigned L i = true
  · rw [ite_eq_right (fun he => Bool.false_ne_true (he.1.symm.trans hs))]
    exact revised_sole_assigned_paid H E ha full hq hw h hs
  have hs' := Bool.eq_false_iff.mpr hs
  have he := revised_sole_two_price H E ha full hq hw h hs'
  have hv : unassigned L i (L.V i) := by
    have hb : unassigned L i (smallerEnd L i) := hs'
    have hl : unassigned L i (largerEnd L i) := h.2.2
    rw [smallerEnd] at hb
    rw [largerEnd] at hl
    split at hb <;> rename_i H'
    · rw [ite_eq_left H'] at hl; exact hl
    exact hb
  have hno := no_unassigned_charge hv
  rw [hno] at he
  have hu := unusedFixed_nonneg L i
  have hm : 0 ≤ lowMargin L rx (smallAssigned L i) i := by
    linarith only [low_margin_bound L rx i,(L.valid i).2.2.2]
  by_cases hp : L.Principal i
  · have hz : (L.step i).increase (L.site i) = 0 := hp
    rw [ite_eq_right (fun h => zero_ne_one (hz.symm.trans h.2)),componentFees,hz,Nat.cast_zero,mul_zero]
    linarith only [he,hm,hu,sole_primary (full _) h hs' hp]
  have hb := secondary_simple L i (full _) (sole_open h) hp
  rw [hno] at hb
  have h0 := savingPair_nonneg L i
  have hc : needyCap L i ≤ 0.084 := min_le_left ..
  have hh := ((L.localPlan _).high_bounds hx (L.in_plan i)).1
  have ht : shortLoss L i ≤ 0.366+high (L.site i) (L.step i) :=
    add_le_add_left ((L.valid i).2.2.1.trans needy_rates.2.2.2.1) _
  have h₀ := sole_simple L i
  split
  · exact le_min (by linarith only [he,hm,hu,hb,h0,hc,hh,ht,h₀]) (by linarith only [he])
  next h1 =>
    have hq' : 2 ≤ (L.step i).increase (L.site i) := by
      have hn : (L.step i).increase (L.site i) ≠ 1 := fun h => h1 ⟨hs',h⟩
      change (L.step i).increase (L.site i) ≠ 0 at hp
      omega
    linarith only [he,hm,hu,hb,h0,hc,hh,ht,h₀,secondary_multiple L i hq']

theorem revised_reverse_price (H : (𝒵).Selection) (E : H.plan.Placed C)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full) (hq : LowDirections L rx q)
    (hw : WitnessDirections L w) (h : soleReverse L i) :
    revisedPrice rx H E a (supplement L rx) i ≤ reverseDue L rx i := by
  have hs := h.2.2.1
  have h1 := revised_reverse_needy H ha hq hw h hs
  have h2 := reverse_partner H ha hq hw h
  have h3 := reverse_base rx h (q i (largerEnd L i))
  have h4 := ends_permute L i (fun U => lowBase L rx i U (q i U))
  have h5 := ends_permute L i (revisedNet rx H a (supplement L rx) i)
  rw [large_net_eq rx H a (supplement L rx) i h.2.1] at h5
  have h6 := revised_aggregate H E full hq a (supplement L rx) h.1
  have cap : ((min 0.084 (Sites.γ * (exactSmall L rx i + exactLarge L rx i) / 2):ℚ):ℝ) =
      needyCap L i := by
    rw [needyCap,Rat.cast_min,Rat.cast_div,Rat.cast_mul,Rat.cast_add,exactSmall_cast,
      exactLarge_cast,show ((0.084:ℚ):ℝ) = 0.084 by norm_num,show ((2:ℚ):ℝ) = 2 by norm_num]
    rfl
  rw [residualLow,lowPending,lowRequest,hs,Sites.Low.required,ite_eq_right (reverse_large rx h).not_ge,
    ite_eq_right Bool.false_ne_true,Sites.Low.needCredit,Rat.cast_add,Rat.cast_add,Rat.cast_add,
    cap,Rat.cast_add,Rat.cast_div,Rat.cast_mul,Rat.cast_sub,Rat.cast_one,exactRate_cast,
    show ((2:ℚ):ℝ) = 2 by norm_num,show Sites.γ = gamma from rfl,
    lowMembers,Rat.cast_add,Rat.cast_mul,memberBill_ordered] at h6
  have hm := Grid.sc_le (min_le_right Sites.G
    (Sites.G₂credit + Sites.Pb (exactRate L rx i) (exactLarge L rx i)))
  rw [Rat.cast_add] at hm
  rw [hs] at h2
  rw [show Sites.γ = gamma from rfl] at h3
  rw [reverseDue,hs,savingPair]
  linarith only [h1,h2,h3,h4,h5,h6,hm,Paths.Global.improvement_nn L i]


end Reservations.Assembly
#print axioms Reservations.Assembly.revised_sole_open_paid
#print axioms Reservations.Assembly.revised_reverse_price
