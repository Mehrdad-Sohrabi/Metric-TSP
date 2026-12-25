import Reservations.ProposalNextPrice
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # The sole selected end uses the ordinary coefficient when the mate is kept -/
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

theorem large_net_eq (rx : RationalData x) (H : Z.Selection) (a : Fin L.m → ℝ)
    (A : ExtraAttachments L) (i : Fin L.m) (h : (y:ℝ) < largeEx L i) :
    revisedNet rx H a A i (largerEnd L i) = extraNet rx H a A i (largerEnd L i) := by
  have hn : ¬ Grid.excess x (largerEnd L i) ≤ 0.24 := by
    rw [endpoint_excess x _ (largerEnd_spec L i).2 (high_large_nn L i)]
    exact (lt_of_le_of_lt (by norm_num [y]) h).not_ge
  simp only [revisedNet,extraNet,lowBonus,gain,ite_eq_right hn]

theorem revised_sole_assigned_small (H : (𝒵).Selection)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full) (hq : LowDirections L rx q)
    (hw : WitnessDirections L w) (h : soleOpen L i) (hs : smallAssigned L i = true) :
    (Sites.Pa (exactRate L rx i):ℝ) +
      (Sites.bonus (Sites.Low.assignedCoeff (exactSmall L rx i)) (exactSmall L rx i)
        (1-exactRate L rx i):ℝ) + (Sites.liftAmount (exactSmall L rx i):ℝ) -
      lowBase L rx i (smallerEnd L i) (q i (smallerEnd L i)) +
      (cQ:ℝ)*chi*phiBill (Grid.excess x (smallerEnd L i)) +
      revisedNet rx H a (supplement L rx) i (smallerEnd L i) + stopSaving L (smallerEnd L i) +
      (gamma:ℝ)*mateMass L i/2 ≤
        (Sites.Ss:ℝ)*exactSmall L rx i + (gamma:ℝ)*high (L.site i) (L.step i)/2 := by
  let B := supplement L rx
  let U := smallerEnd L i
  obtain ⟨hf,hk,h0,hy,_⟩ := low_domain L rx i h.1
  have hj := (smallerEnd_spec L i).2.trans (exactSmall_cast L rx i).symm
  have hu := (smallerEnd_spec L i).1
  have he := extra_selected rx H a B hu hj h0 hy
  have hr := revised_ordinary L rx hu ⟨sole_open h,.inr (sole_held h)⟩ hj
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
  have hg := table_activation H B rx hj h0 hy hr (Sites.Low.coeff_le_assigned _)
    (Sites.Low.bonus_bounds h0).1 le_rfl (1-exactRate L rx i+0.37) hv
    (by rw [Rat.cast_add,Rat.cast_sub,Rat.cast_one,exactRate_cast,show ((0.37:ℚ):ℝ) = 0.37 by norm_num]
        linarith only [hpair]) hs'
  have hb := Grid.sc_le (Sites.Low.bonusUpgrade _ _ hf hk.le h0)
  rw [Rat.cast_add] at hb
  rw [open_revised_net H rx ha hq hw (sole_open h),mate_small rx h,
    assigned_base_price L rx _ _ _ hs hy']
  have ho := mul_nonneg gamma_nn (freeOutput_bounds L i U).1
  dsimp only [B,U] at he hg ho
  linarith only [he,hg,hb,ho]

theorem revised_sole_small_needy (H : (𝒵).Selection) (ha : FarDirections L a)
    (hq : LowDirections L rx q) (hw : WitnessDirections L w) (h : soleOpen L i)
    (hs : smallAssigned L i = false) :
    (gamma:ℝ)*(1-(L.trial i).z)/2 +
      (Sites.bonus (Sites.Low.coeff (exactSmall L rx i)) (exactSmall L rx i)
        (1-exactRate L rx i):ℝ) -
      lowBase L rx i (smallerEnd L i) (q i (smallerEnd L i)) +
      (cQ:ℝ)*chi*phiBill (Grid.excess x (smallerEnd L i)) +
      revisedNet rx H a (supplement L rx) i (smallerEnd L i) + stopSaving L (smallerEnd L i) +
      1.5*(gamma:ℝ)*freeOutput L i (smallerEnd L i) ≤
        (Sites.Ss:ℝ)*exactSmall L rx i + (gamma:ℝ)*shortLoss L i := by
  let B := supplement L rx
  let U := smallerEnd L i
  obtain ⟨_,_,h0,hy,_⟩ := low_domain L rx i h.1
  have hj := (smallerEnd_spec L i).2.trans (exactSmall_cast L rx i).symm
  have hu := (smallerEnd_spec L i).1
  have he := extra_selected rx H a B hu hj h0 hy
  have hr := revised_ordinary L rx hu ⟨sole_open h,.inr (sole_held h)⟩ hj
  have hm := ExtraAttachments.Valid.no_upper rx B (sole_open h) U
  have hv : mateMass L i ≤ (𝒵).incoming i U + B.inc i U + B.pair rx i U := by
    rw [hm,show B.mate i U = mateMass L i from mate_small rx h]
    exact le_add_of_nonneg_left (add_nonneg ((𝒵).incoming_bounds _ _).1 (freeOutput_bounds L i U).1)
  have hpair : 1-(L.trial i).z-shortLoss L i ≤ mateMass L i := le_max_right ..
  have hg := table_activation H B rx hj h0 hy hr (Sites.Low.coeff_le_assigned _)
    (Sites.Low.bonus_bounds h0).1 le_rfl (1-exactRate L rx i) hv
    (by rw [Rat.cast_sub,Rat.cast_one,exactRate_cast]; linarith only [hpair]) (shortLoss_nn L i)
  have hn : (L.localPlan (L.site i)).hasLow (L.step i) (smallerEnd L i) = false := hs
  have hb : lowBase L rx i (smallerEnd L i) (q i (smallerEnd L i)) = 0 := by
    simp [lowBase,baseLow,lowFixed,lowShortfall,hn]
  rw [hb,open_revised_net H rx ha hq hw (sole_open h),mate_small rx h]
  dsimp only [B,U] at he hg
  linarith only [he,hg,mul_le_mul_of_nonneg_left hpair gamma_nn]

theorem revised_reverse_needy (H : (𝒵).Selection) (ha : FarDirections L a)
    (hq : LowDirections L rx q) (hw : WitnessDirections L w) (h : soleReverse L i)
    (hs : smallAssigned L i = false) :
    (gamma:ℝ)*(1-(L.trial i).z)/2 +
      (Sites.bonus (Sites.Low.coeff (exactSmall L rx i)) (exactSmall L rx i)
        (1-exactRate L rx i):ℝ) -
      lowBase L rx i (smallerEnd L i) (q i (smallerEnd L i)) +
      (cQ:ℝ)*chi*phiBill (Grid.excess x (smallerEnd L i)) +
      revisedNet rx H a (supplement L rx) i (smallerEnd L i) + stopSaving L (smallerEnd L i) +
      (Sites.G₂credit:ℝ) ≤
        (Sites.Ss:ℝ)*exactSmall L rx i + reverseDemand L i := by
  let B := supplement L rx
  let U := smallerEnd L i
  obtain ⟨_,_,h0,hy,_⟩ := low_domain L rx i h.1
  have hj := (smallerEnd_spec L i).2.trans (exactSmall_cast L rx i).symm
  have hu := (smallerEnd_spec L i).1
  have he := extra_selected rx H a B hu hj h0 hy
  have hr := revised_ordinary L rx hu ⟨reverse_open h,.inl hs⟩ hj
  have hm := ExtraAttachments.Valid.no_upper rx B (reverse_open h) U
  have hn : (L.localPlan (L.site i)).hasLow (L.step i) (smallerEnd L i) = false := hs
  have hb : lowBase L rx i (smallerEnd L i) (q i (smallerEnd L i)) = 0 := by
    simp [lowBase,baseLow,lowFixed,lowShortfall,hn]
  have hv : freeOutput L i U + B.mate i U ≤ (𝒵).incoming i U + B.inc i U + B.pair rx i U := by
    rw [hm]; exact add_le_add (le_add_of_nonneg_left ((𝒵).incoming_bounds _ _).1) le_rfl
  have law (d : ℝ) (hd : 0 ≤ d) (hle : 1-(L.trial i).z-(freeOutput L i U+B.mate i U) ≤ d) :
      (Sites.bonus (Sites.Low.coeff (exactSmall L rx i)) (exactSmall L rx i)
        (1-exactRate L rx i):ℝ) ≤ (gamma:ℝ)/2*Column.phi*exactSmall L rx i +
          lowBonus (revisedRate L rx) (𝒵) B.inc (B.pair rx) i U + (gamma:ℝ)*d/2 :=
    table_activation H B rx hj h0 hy hr (Sites.Low.coeff_le_assigned _) (Sites.Low.bonus_bounds h0).1
      le_rfl (1-exactRate L rx i) hv
      (by rw [Rat.cast_sub,Rat.cast_one,exactRate_cast]; exact hle) hd
  rw [hb,open_revised_net H rx ha hq hw (reverse_open h),reverseDemand]
  have ho := (freeOutput_bounds L i U).1
  split
  next hk =>
    have hh : B.mate i U = mateMass L i := ite_eq_left ⟨reverse_open h,hk,hu,
      .inl ((smallerEnd_spec L i).2.trans_le (high_small_bound L i))⟩
    have hpair : 1-(L.trial i).z-shortLoss L i ≤ mateMass L i := le_max_right ..
    have hg := law _ (shortLoss_nn L i) (by linarith only [ho,hh,hpair])
    dsimp only [B,U] at he hg hh ho
    rw [hh]
    linarith only [he,hg,mul_le_mul_of_nonneg_left hpair gamma_nn,mul_nonneg gamma_nn ho]
  next hk =>
    have hf := (output_present L i hu hk hs).2.2
    have hp : 0 ≤ B.mate i U := (supplement_bound L rx i U).1
    have h₀ : (f:ℝ) ≤ fH := by norm_num [f,fH]
    have hg := law ((fH:ℝ)-f+missingAt L i U)
      (add_nonneg (sub_nonneg.mpr h₀) (missingAt_nn L i U))
      (by dsimp only [U] at *; linarith only [hf,hp,(L.valid i).2.2.2])
    have hG : (Sites.G₂credit:ℝ) = 3*(gamma:ℝ)*(1-(fH:ℝ))/2 -
        (gamma:ℝ)*(1-(f:ℝ))/2 - (gamma:ℝ)*((fH:ℝ)-f)/2 := by
      rw [Sites.G₂credit,Sites.G₁,Sites.G]; push_cast; rfl
    dsimp only [B,U] at he hg hp
    rw [hG,hf]
    linarith only [he,hg,mul_nonneg gamma_nn hp,mul_le_mul_of_nonneg_left (L.valid i).2.2.2 gamma_nn]


end Reservations.Assembly
#print axioms Reservations.Assembly.revised_sole_assigned_small
#print axioms Reservations.Assembly.revised_reverse_needy
