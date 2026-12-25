import Reservations.SiteNeedyMixed
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Price of a primary open low site with two selected members
The only uncovered class needs the cheapest attachment to the remaining
component in §12 (“Both needy”). A rate of 0.020 suffices there.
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


def cheapestClass (L : D.Schedules hx) (i : Fin L.m) :=
  selectedOpen L i ∧ openPrimary L i ∧ twoNeedy L i ∧
  (theta:ℝ) < shortLoss L i ∧ shortLoss L i < 0.38 ∧
  mateDifference x (L.step i) < 0.011 ∧ largeEx L i < 0.084 ∧
  (L.trial i).z < (f:ℝ)+0.00057

def cheapestDue (L : D.Schedules hx) (i : Fin L.m) :=
  if cheapestClass L i then (0.020:ℝ) else 0

theorem cheapestDue_nonneg (L : D.Schedules hx) (i : Fin L.m) :
    0 ≤ cheapestDue L i := by rw [cheapestDue]; split <;> norm_num

theorem kept_large_strong (L : D.Schedules hx) (rx : RationalData x) (i : Fin L.m)
    (hi : selectedOpen L i) (hk : keepMate L i)
    (hn : openPrimary L i) (hs : (theta:ℝ) ≤ shortLoss L i) :
    openTotal L rx i + 1.48*(shortLoss L i - (theta:ℝ)) +
      1.88*mateDifference x (L.step i) ≤ siteY L L.sideCredit i + 0.0295 := by
  have hm : pairShort L i = shortLoss L i - (theta:ℝ) + 0.17 :=
    max_eq_right (by linarith only [hs])
  have h₁ := both_kept_cost L rx i hi hk
  rw [hm] at h₁
  have h₂ := Grid.sc_le (by decide +kernel :
    2*Sites.g₀+1155/10000+gamma*(Column.theta+17/100) ≤ Sites.β*Column.theta+295/10000)
  have h₃ : 2*(gamma:ℝ) + 1.48 ≤ (Sites.β:ℝ) := by
    linarith only [needy_rates.2.1,needy_rates.2.2.2.2.2.2.1]
  push_cast at h₂
  rw [openTotal]
  linarith only [h₁,h₂,mul_nonneg (sub_nonneg.mpr h₃) (sub_nonneg.mpr hs),
    primary_direction_funds L i hn,
    mul_le_mul_of_nonneg_right needy_rates.2.2.2.2.2.2.2
      ((L.localPlan _).mateDifference_nn (L.in_plan i)),
    mul_nonneg gamma_nn (freeOutput_bounds L i (L.U i)).1,
    mul_nonneg gamma_nn (freeOutput_bounds L i (L.V i)).1]

theorem primary_cheapest (H : (𝒵).Selection) (E : H.plan.Placed C)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full) (hq : LowDirections L rx q)
    (hw : WitnessDirections L w) (hi : selectedOpen L i) (hp : openPrimary L i)
    (hk : keepMate L i) (ht : twoNeedy L i) (hs : (theta:ℝ) < shortLoss L i) :
    extraPrice rx H E a (supplement L rx) i + componentFees L i ≤ cheapestDue L i := by
  have h := open_price H E ha full hq hw hi
  have hb := kept_large_strong L rx i hi hk hp hs.le
  have hst := (L.localPlan _).primary_no_surcharge hx (full _) (L.in_plan i) hi.1.1 hp.1
  rw [hst] at h
  have hf : componentFees L i = 0 := by
    have hz : (L.step i).increase (L.site i) = 0 := hp.1
    simp [componentFees,hz]
  have he : exactLarge L rx i ≤ Sites.y := by
    apply (Rat.cast_le (K:=ℝ)).mp
    rw [exactLarge_cast]
    exact hi.2
  rw [lowMargin,Sites.Low.slack,ite_eq_left he,Rat.cast_add,Rat.cast_mul,
    Rat.cast_sub,exactRate_cast,show ((0.00951:ℚ):ℝ) = 0.00951 by norm_num,
    show ((35.5:ℚ):ℝ) = 35.5 by norm_num,show Sites.f = f by rfl] at h
  rw [openTotal] at hb
  have h0 := savingPair_nonneg L i
  have hd := (L.localPlan _).mateDifference_nn (L.in_plan i)
  have hz := (L.valid i).2.2.2
  have bound : extraPrice rx H E a (supplement L rx) i + componentFees L i +
      savingPair L i + 1.48*(shortLoss L i - (theta:ℝ)) +
        1.88*mateDifference x (L.step i) + 35.5*((L.trial i).z - (f:ℝ)) ≤ 0.01999 :=
    by linarith only [h,hf,hb,unusedFixed_nonneg L i]
  rw [cheapestDue]
  split
  · linarith only [bound,h0,hd,hz,hs]
  next hnot =>
    by_contra! hpos
    have h₁ : shortLoss L i < 0.38 := by
      linarith only [hpos,bound,h0,hd,hz,needy_rates.2.2.2.1]
    have h₂ : mateDifference x (L.step i) < 0.011 := by
      linarith only [hpos,bound,h0,hz,hs]
    have hm : mateDifference x (L.step i) ≤ (L.trial i).z := by
      linarith only [h₂,hz,show (0.16:ℝ) ≤ f by norm_num [f]]
    exact hnot ⟨hi,hp,ht,hs,h₁,h₂,
      by linarith only [hpos,bound,hd,hz,hs,stopped_low_gain L i hm],
      by linarith only [hpos,bound,h0,hd,hs]⟩

theorem keep_if_closed (hi : lowOpen L i) (hn : ¬openPrimary L i) :
    keepMate L i := by
  have hf (U) : freeOutput L i U = 0 := ite_eq_right (fun h => hn h.1.2.1)
  rcases open_unassigned hi with h|h
  · exact ⟨L.U i,mem_insert_self ..,h,hf _⟩
  exact ⟨L.V i,mem_insert_of_mem (mem_singleton_self _),h,hf _⟩

theorem open_primary_paid (H : (𝒵).Selection) (E : H.plan.Placed C)
    (ha : FarDirections L a) (full : ∀ R, (L.localPlan R).Full) (hq : LowDirections L rx q)
    (hw : WitnessDirections L w) (hi : selectedOpen L i) (hp : L.Principal i) :
    extraPrice rx H E a (supplement L rx) i + componentFees L i ≤ cheapestDue L i := by
  have paid (h : openTotal L rx i ≤ siteY L L.sideCredit i) :
      extraPrice rx H E a (supplement L rx) i + componentFees L i ≤ cheapestDue L i := by
    linarith only [activation_margin H E ha full hq hw hi hp,h,
      savingPair_nonneg L i,cheapestDue_nonneg L i]
  by_cases hd : (L.localPlan (L.site i)).D ≤ 0
  · have hk := keep_if_closed hi.1 (fun h => hd.not_gt h.2)
    exact paid (kept_zero L rx i hi hk hp hd)
  have hn : openPrimary L i := ⟨hp,lt_of_not_ge hd⟩
  by_cases hk : keepMate L i
  · by_cases hs : shortLoss L i ≤ (theta:ℝ)
    · exact paid (kept_larger L rx i (full _) hi hk hn hs)
    by_cases ht : twoNeedy L i
    · exact primary_cheapest H E ha full hq hw hi hn hk ht (lt_of_not_ge hs)
    exact paid (kept_mixed L rx i hi hk hn (lt_of_not_ge hs).le ht)
  exact (primary_unkept H E ha full hq hw hi hn hk).trans (cheapestDue_nonneg L i)
end Reservations.Assembly
