import Reservations.CloudKruskalFeeMutePrice
import Reservations.CloudKruskalFeeSelected
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! A muted mate at a low site. If the tested member is small, the
kept pair has zero available mass. Otherwise, the geometric stop at
the tested member covers a half excess at least as large as the mate's.
The actual row coefficient supplies the remaining secondary credit. -/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests SiteRequests.Selection Bands.Region.Schedule Discount
set_option maxHeartbeats 3100000
set_option maxRecDepth 9000
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {C : ChildTrees D} {rx : RationalData x} {i : Fin L.m}
  {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
  {U V : Piece (n+1)}
local notation "𝒵" => fundedRequests L p q t l w
open Exterior.Controls.Region (φ phiBill)


variable {a : Fin L.m → ℝ}

theorem row_cost_bounds (rx : RationalData x) (hi : lowOpen L i) :
    (gamma:ℝ)*high (L.site i) (L.step i) ≤ rowCost L rx i ∧
    rowCost L rx i ≤ (gamma:ℝ)*shortLoss L i ∧
    rowCost L rx i + (gamma:ℝ)*smallEx L i/2 ≤
      (gamma:ℝ)*(shortLoss L i + 0.42 + high (L.site i) (L.step i))/2 := by
  obtain ⟨_,_,h0,hy,_⟩ := low_domain L rx i hi.1
  let α := (Sites.Low.coeff (exactSmall L rx i):ℝ)
  have ha : 0 ≤ α := Rat.cast_nonneg.mpr (Sites.Low.bonus_bounds h0).1
  have hb : α ≤ 1 := (Rat.cast_le.mpr (Sites.Low.bonus_bounds h0).2.1).trans_eq Rat.cast_one
  have hc := Grid.sc_le (Sites.Low.mute_bound h0 hy)
  rw [Rat.cast_add,Rat.cast_mul,exactSmall_cast,show ((0.42:ℚ):ℝ) = 0.42 by norm_num,
    show Sites.θ = Column.theta from rfl] at hc
  have hd : α * (L.trial i).b + smallEx L i ≤ 0.42 := by
    dsimp only [α] at *
    linarith only [hc,mul_le_mul_of_nonneg_left (L.valid i).2.2.1 ha]
  have hn := mul_nonneg (add_nonneg zero_le_one ha) (L.valid i).2.1
  have hu := mul_le_mul_of_nonneg_right hb (L.valid i).2.1
  dsimp only [α] at hn hu hd
  rw [rowCost,shortLoss]
  refine ⟨?_,?_,?_⟩ <;> linarith only [mul_le_mul_of_nonneg_left hd gamma_nn,
    mul_le_mul_of_nonneg_left hu gamma_nn,mul_nonneg gamma_nn hn]

theorem kept_cost_bounds (rx : RationalData x) (hi : lowOpen L i) :
    keptCost L rx i ≤ 0.638 + 0.735 * shortLoss L i ∧
    keptCost L rx i ≤ 0.818 + 0.735 * high (L.site i) (L.step i) ∧
    keptCost L rx i + (gamma:ℝ)*smallEx L i/2 ≤
       0.831 + 0.735 * high (L.site i) (L.step i) := by
  obtain ⟨_,hu,hd⟩ := row_cost_bounds rx hi
  have hh := ((L.localPlan _).high_bounds hx (L.in_plan i)).1
  have ht : high (L.site i) (L.step i) ≤ shortLoss L i :=
    le_add_of_nonneg_left (L.valid i).2.1
  have hs := (open_scalars L i hi).1
  have hm := mul_le_mul_of_nonneg_right needy_rates.2.1 hh
  rw [keptCost]
  refine ⟨?_,?_,?_⟩
  · linarith only [hu,ht,hm,mul_le_mul_of_nonneg_right needy_rates.2.1 (shortLoss_nn L i)]
  · linarith only [hu,hs,hm]
  · linarith only [hd,hs,hm,needy_rates.2.1]

theorem paid_kept_price (H : (𝒵).Selection) (E : H.plan.Placed C)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full) (hq : LowDirections L rx q)
    (hw : WitnessDirections L w) (hi : lowOpen L i) (hk : keepMate L i)
    (hv : unassigned L i (L.V i)) (hy : (y:ℝ) < largeEx L i) :
    revisedPrice rx H E a (supplement L rx) i + savingPair L i + siteY L L.sideCredit i ≤
      keptCost L rx i := by
  have hM : 0 ≤ lowMargin L rx (smallAssigned L i) i := by
    linarith only [low_margin_bound L rx i,(L.valid i).2.2.2]
  have hf := unusedFixed_nonneg L i
  have hs := no_unassigned_charge hv
  by_cases hl : largeAssigned L i = false
  · have h : soleOpen L i := ⟨hi.1,hy,hl⟩
    cases hc : smallAssigned L i with
    | false => linarith only [kept_sole_price H E ha full hq hw h hc,hM,hf,hs]
    | true =>
      have he := revised_sole_assigned_price H E ha full hq hw h hc
      have hn := (row_cost_bounds rx hi).1
      have hu : singleCap L i ≤ 0.120 := min_le_left ..
      rw [keptCost]
      rw [shortLoss] at he
      linarith only [he,hn,hu,hM,hf,hs,mul_le_mul_of_nonneg_right needy_rates.2.1 (L.valid i).2.1,
        (L.valid i).2.2.1,needy_rates.2.2.2.1]
  have h : soleReverse L i := ⟨hi.1,hy,hi.2.resolve_right hl,Bool.eq_true_of_not_eq_false hl⟩
  linarith only [kept_reverse_price H E ha full hq hw h hk,hM,hf,hs]

theorem mute_secondary_payment (full : (L.localPlan (L.site i)).Full)
    (hi : lowOpen L i) (hv : unassigned L i (L.V i))
    (hn : ¬L.Principal i) (hd : (L.trial i).z < mateDifference x (L.step i)) :
    0.767 + 0.735 * high (L.site i) (L.step i) + componentFees L i ≤ siteY L L.sideCredit i := by
  have hh := ((L.localPlan _).high_bounds hx (L.in_plan i)).1
  by_cases h1 : (L.step i).increase (L.site i) = 1
  · let Q := L.localPlan (L.site i)
    let s := L.step i
    have hs : s ∈ Q.steps := L.in_plan i
    have ha := (Q.bounded hx hs).1
    have hf : 0.129 ≤ 1.16 * mateDifference x s := by
      dsimp only [s]
      linarith only [hd,(L.valid i).2.2.2,show (0.16:ℝ) ≤ f by norm_num [f]]
    rw [componentFees,h1,Nat.cast_one]
    change 0.767 + 0.735 * high (L.site i) s + 0.073 * 1 ≤ Q.incidencePay hx s
    change 0 ≤ high (L.site i) s at hh
    rcases (Q.sideCredit_bounds hx hs).2.eq_or_lt with strong|weak
    · linarith only [Q.strong_one_payment hx hs h1 strong,hh,ha]
    have hp := Q.low_weak_payment hx full hs h1 hi.1 weak
    rw [min_eq_left hf] at hp
    linarith only [hp,hh,ha]
  have h₂ : 2 ≤ (L.step i).increase (L.site i) := by
    change (L.step i).increase (L.site i) ≠ 0 at hn
    omega
  linarith only [secondary_simple L i full hi hn,no_unassigned_charge hv,secondary_multiple L i h₂]

theorem mute_primary_payment (full : (L.localPlan (L.site i)).Full)
    (hi : lowOpen L i) (hv : unassigned L i (L.V i)) (hy : cutSum x (L.V i)-2 ≤ (y:ℝ))
    (hf : freeOutput L i (L.V i) = 0)
    (hp : L.Principal i) (hd : (L.trial i).z < mateDifference x (L.step i)) :
    0.638 + 0.735 * shortLoss L i + componentFees L i ≤ siteY L L.sideCredit i := by
  have hs := shortLoss_nn L i
  rw [componentFees,show (L.step i).increase (L.site i) = 0 from hp,Nat.cast_zero,mul_zero,add_zero]
  by_cases hc : (L.localPlan (L.site i)).D ≤ 0
  · linarith only [zero_simple L i hp hc,hs]
  have ho : openPrimary L i := ⟨hp,lt_of_not_ge hc⟩
  have pa := primary_simple L i ho
  by_cases hg : 0.30 ≤ shortLoss L i
  · linarith only [pa,hg,hd,(L.valid i).2.2.2,show (0.16:ℝ) ≤ f by norm_num [f]]
  by_cases hm : missingAt L i (L.V i) ≤ (Column.theta:ℝ)
  · have he : eligibleEnd L i (L.V i) :=
      ⟨hi,ho,⟨mem_insert_of_mem (mem_singleton_self _),hv,hy⟩,hm⟩
    have no : ¬offersFinal L i (L.V i) := by
      intro hn
      rw [freeOutput,ite_eq_left ⟨he,hn⟩] at hf
      linarith only [hf,hm,show (fH:ℝ)+(Column.theta:ℝ) < 1 by norm_num [fH,Column.theta]]
    linarith only [later_simple L i full he no,hg]
  have he : L.V i ≠ L.U i := (L.avail i).adj.ne.symm
  rw [missingAt,ite_eq_right he,farLoss] at hm
  change ¬(L.trial i).b + mateDifference x (L.step i) + high (L.site i) (L.step i) ≤ (Column.theta:ℝ) at hm
  rw [shortLoss] at pa hg ⊢
  linarith only [pa,hg,hm,needy_rates.2.2.1]

end Reservations.Assembly
#print axioms Reservations.Assembly.paid_kept_price
#print axioms Reservations.Assembly.mute_primary_payment
#print axioms Reservations.Assembly.mute_secondary_payment

