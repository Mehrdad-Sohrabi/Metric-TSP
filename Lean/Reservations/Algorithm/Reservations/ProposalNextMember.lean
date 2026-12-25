import Reservations.ProposalNextPrice
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # The assigned and unassigned member at a low site with two selected ends -/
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

def keptExtra (L : D.Schedules hx) (i : Fin L.m) (U : Piece (n+1)) :=
  if unassigned L i U ∨ ¬keepMate L i then (0:ℝ) else (gamma:ℝ)*high (L.site i) (L.step i)/2

theorem keptExtra_total (hi : lowOpen L i) :
    keptExtra L i (L.U i) + keptExtra L i (L.V i) =
      if twoNeedy L i ∨ ¬keepMate L i then 0 else (gamma:ℝ)*high (L.site i) (L.step i)/2 := by
  by_cases hk : keepMate L i
  · rw [keptExtra,keptExtra,twoNeedy]
    rcases open_unassigned hi with h|h
    · simp only [h,hk,true_or,true_and,not_true_eq_false,or_false,ite_true,zero_add]
    simp only [h,hk,true_or,and_true,not_true_eq_false,or_false,ite_true,add_zero]
  rw [keptExtra,keptExtra,ite_eq_left (.inr hk),ite_eq_left (.inr hk),ite_eq_left (.inr hk),add_zero]

theorem revised_open_selected_member (H : (𝒵).Selection) (ha : FarDirections L a)
    (full : ∀ R, (L.localPlan R).Full) (hq : LowDirections L rx q) (hw : WitnessDirections L w)
    (hi : lowOpen L i) (hu : U ∈ (L.step i).ends)
    {j : ℚ} (hj : cutSum x U - 2 = (j:ℝ)) (h0 : 0 ≤ j) (hy : j ≤ Sites.y)
    (hr : bonusRate L rx i U = (Sites.Low.assignedCoeff j:ℝ)) :
    (Sites.Low.memberCredit ((L.localPlan (L.site i)).hasLow (L.step i) U)
        (exactRate L rx i) j:ℝ) - lowBase L rx i U (q i U) +
      (cQ:ℝ)*chi*phiBill (Grid.excess x U) + revisedNet rx H a (supplement L rx) i U -
      (Sites.Ss:ℝ)*j + stopSaving L U ≤ openDemand L rx i U + keptExtra L i U := by
  let B := supplement L rx
  have he := extra_selected rx H a B hu hj h0 hy
  obtain ⟨hf,_,hh,hc⟩ := Sites.Low.bonus_bounds h0
  have hz := hi.1
  have hy' : cutSum x U - 2 ≤ (y:ℝ) := hj.trans_le (Rat.cast_le.mpr hy)
  have hm := ExtraAttachments.Valid.no_upper rx B hi U
  have hp : (0:ℝ) ≤ B.mate i U := (supplement_bound L rx i U).1
  have hinc : B.inc i U = freeOutput L i U := rfl
  rw [open_revised_net H rx ha hq hw hi U,openDemand]
  rw [Sites.Low.memberCredit]
  by_cases h : (L.localPlan (L.site i)).hasLow (L.step i) U = true
  · have hn : ¬unassigned L i U := by simp [unassigned,h]
    have ht := (low_fixed_at L rx (full _) hz (((hq i).2 hz).1 U hu)).2.2
    have hv : q i U ≤ (𝒵).incoming i U + B.inc i U + B.pair rx i U := by
      rw [hm,hinc]
      linarith only [low_incoming p q t l w hz (hy'.trans y_le_plus),hp,(freeOutput_bounds L i U).1]
    have hu' : (Sites.assigned j:ℝ) ≤ 0.0915 := by rw [Sites.assigned]; split <;> norm_num
    rw [ite_eq_left h,ite_eq_right hn,assigned_base_price L rx i U (q i U) h hy',
      Rat.cast_add,Rat.cast_add,Rat.cast_div,show ((2:ℚ):ℝ) = 2 by norm_num,keptExtra]
    by_cases hk : keepMate L i
    · rw [ite_eq_right (not_or.mpr ⟨hn,not_not.mpr hk⟩)]
      have hmate : B.mate i U = mateMass L i := ite_eq_left ⟨hi,hk,hu,.inl hy'⟩
      have hb : q i U + mateMass L i ≤ (𝒵).incoming i U + B.inc i U + B.pair rx i U := by
        rw [hm,hmate]
        exact add_le_add (le_add_of_le_of_nonneg (low_incoming p q t l w hz (hy'.trans y_le_plus))
          (freeOutput_bounds L i U).1) le_rfl
      have hs : 0 ≤ 1-(L.trial i).z-q i U+high (L.site i) (L.step i) :=
        add_nonneg (sub_nonneg.mpr ht) ((L.localPlan _).high_bounds hx (L.in_plan i)).1
      have hpair : 0.37-high (L.site i) (L.step i) ≤ mateMass L i := by
        refine le_trans ?_ (le_max_right ..)
        rw [shortLoss]
        linarith only [hz,(L.valid i).2.2.1,show (k0:ℝ)+(Column.theta:ℝ) ≤ 0.63 by norm_num [k0,Column.theta]]
      have hr' := revised_ordinary L rx hu ⟨hi,.inr hk⟩ hj
      have hg := table_activation H B rx hj h0 hy hr' (Sites.Low.coeff_le_assigned _) hf le_rfl
        (1-exactRate L rx i+0.37) hb
        (by rw [Rat.cast_add,Rat.cast_sub,Rat.cast_one,exactRate_cast,show ((0.37:ℚ):ℝ) = 0.37 by norm_num]
            linarith only [hpair]) hs
      obtain ⟨h₀,h₁,_⟩ := low_domain L rx i hz
      have hh' := Grid.sc_le (Sites.Low.bonusUpgrade _ _ h₀ h₁.le h0)
      rw [Rat.cast_add] at hh'
      have hl : 0 ≤ (Sites.liftAmount j:ℝ) := by rw [Sites.liftAmount];split_ifs <;> norm_num
      linarith only [he,hg,hh',hl,hu']
    rw [ite_eq_left (.inr hk)]
    have hr' : revisedRate L rx i U = (Sites.Low.assignedCoeff j:ℝ) :=
      (show revisedRate L rx i U = bonusRate L rx i U from
        ite_eq_right (fun h => h.2.elim hn hk)).trans hr
    have hg := table_activation H B rx hj h0 hy hr' le_rfl hh le_rfl (1-exactRate L rx i)
      (s := 1-(L.trial i).z-q i U) hv
      (by rw [Rat.cast_sub,Rat.cast_one,exactRate_cast]) (sub_nonneg.mpr ht)
    linarith only [he,hg,hu']
  have hn : unassigned L i U := Bool.eq_false_iff.mpr h
  have hbase : lowBase L rx i U (q i U) = 0 := by
    simp [lowBase,baseLow,lowFixed,lowShortfall,h]
  have ht : freeOutput L i U + B.mate i U ≤
      (𝒵).incoming i U + B.inc i U + B.pair rx i U := by
    rw [hm,hinc]; linarith only [((𝒵).incoming_bounds i U).1]
  have hr' := revised_ordinary L rx hu ⟨hi,.inl hn⟩ hj
  have hg := table_activation H B rx hj h0 hy hr' (Sites.Low.coeff_le_assigned j) hf le_rfl
    (1-exactRate L rx i-Sites.θ+Sites.η₀)
    (s := max 0 (needyTarget L i-(freeOutput L i U+B.mate i U))) ht
    (by rw [Rat.cast_add,Rat.cast_sub,Rat.cast_sub,Rat.cast_one,exactRate_cast,
          show (Sites.η₀:ℝ) = 0.17 by norm_num [Sites.η₀]]
        exact le_max_right ..) (le_max_left ..)
  have hn' : (Sites.needy j:ℝ) ≤ 0.1155 :=
    (Rat.cast_le.mpr (min_le_left _ _)).trans_eq (by norm_num)
  rw [ite_eq_right h,ite_eq_left hn,hbase,keptExtra,ite_eq_left (.inl hn)]
  rw [Rat.cast_add,Rat.cast_add,Rat.cast_add,Rat.cast_div,Rat.cast_mul,Rat.cast_sub,
    Rat.cast_one,exactRate_cast,Rat.cast_div,show ((2:ℚ):ℝ) = 2 by norm_num,show Sites.γ = gamma from rfl]
  linarith only [he,hg,hn']

end Reservations.Assembly
#print axioms Reservations.Assembly.revised_open_selected_member
