import Reservations.SiteNextReceipts
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Paying for all the direct omissions at a represented site

When the principal attachment is omitted, the price saved on that
label covers the reservation correction. The width then covers
one further premium. Otherwise every touched block is secondary.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Incidence Incidence.Plan Incidence.Plan.Interleaved
open Bands.Region.Step Bands.Residual
set_option maxHeartbeats 1100000
set_option maxRecDepth 4800
variable {n : ℕ} [NeZero n] {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {h : ℝ} {j : ℤ}
  {D E : Finset (Piece n)} {e : Label n} {i : Fin L.m} {V : Piece n}
  (J : Finset ℤ) (A : ∀ j, Board L j)
  (hh : h ∈ Set.Ioc 0 0.07204) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
  (W : Realized L T)

omit [NeZero n] in
theorem mate_saves (i : Fin L.m) :
    forfeited W i ≤ unitAt L i * ((L.trial i).z + Bands.ratio) := by
  obtain ⟨lo,up,_,_⟩ := W.limits_prices i
  have price : unitAt L i ≤ d.adjusted (c (W.plan.alt i)) :=
    (d.adjusted_window (W.repair_window i).1 (W.repair_window i).2).1
  have nn : 0 ≤ 1 - (L.trial i).z := by
    rw [← W.rate i,Plan.rate,sub_sub_cancel]
    exact sum_nonneg fun _ _ => hx.1 _
  have cover := mul_le_mul_of_nonneg_left (le_min lo price) nn
  rw [forfeited,Slot.original_save,W.rate]
  refine (min_le_left _ _).trans ?_
  change d.adjusted (c (W.plan.a i)) ≤ unitAt L i * (1+Bands.ratio) at up
  unfold save Windows.clipped
  change (1-(L.trial i).z) * unitAt L i ≤ _ at cover
  linarith only [cover,up]

omit [NeZero n] in
theorem second_saves (i : Fin L.m) :
    forfeited W i ≤ unitAt L i * (L.trial i).z + Windows.clipped d (W.plan.b i) - unitAt L i := by
  have second : unitAt L i ≤ d.adjusted (c (W.plan.b i)) :=
    (d.adjusted_window (W.second_window i).1 (W.second_window i).2).1
  have price : unitAt L i ≤ d.adjusted (c (W.plan.alt i)) :=
    (d.adjusted_window (W.repair_window i).1 (W.repair_window i).2).1
  have nn : 0 ≤ 1 - (L.trial i).z := by
    rw [← W.rate i,Plan.rate,sub_sub_cancel]
    exact sum_nonneg fun _ _ => hx.1 _
  have cover := mul_le_mul_of_nonneg_left (le_min second price) nn
  rw [forfeited,Slot.original_save,W.rate]
  refine (min_le_right _ _).trans ?_
  unfold save Windows.clipped
  linarith only [cover]

def returnCredit (i : Fin L.m) :=
  unitAt L i * (((reachedBlocks (h:=h) J A i).card:ℝ) - 1) * (1+h)

include hh hc hT W in
theorem pay_blocks (i : Fin L.m) :
    forfeited W i + unitAt L i + returnCredit (h:=h) J A i ≤
      unitAt L i * Rows.toll L h i + ∑ e ∈ stepDrops (h:=h) J A T i, Windows.clipped d e := by
  have pr := step_prices (h:=h) J A hc hT W i
  have count := secondary_count (h:=h) J A i
  let S := reachedBlocks (h:=h) J A i
  let m : ℝ := (L.step i).increase (L.site i)
  have pos : 0 ≤ unitAt L i := (Windows.floor_pos d _).le
  have rat : h ≤ Bands.ratio := hh.2.trans (by norm_num [Bands.ratio,Column.ds,Column.u,Column.rho])
  rw [Rows.toll,returnCredit]
  by_cases yes : (L.step i).C ∈ S
  · rw [ite_eq_left yes] at pr
    have rem : (otherBlocks (h:=h) J A i).card + 1 = S.card := card_erase_add_one yes
    have bound : (S.card:ℝ) ≤ m + 1 := by
      unfold m
      exact_mod_cast (show S.card ≤ (L.step i).increase (L.site i) + 1 by omega)
    have gap : (S.card:ℝ)-1 ≤ max 0 (m-1)+1 := by
      linarith only [bound,le_max_right (0:ℝ) (m-1)]
    have prem := mul_le_mul_of_nonneg_left gap (mul_nonneg pos hh.1.le)
    unfold S m at prem
    linarith only [pr,prem,second_saves W i,mul_le_mul_of_nonneg_left rat pos]
  rw [ite_eq_right yes] at pr
  rw [otherBlocks,erase_eq_of_notMem yes] at count
  have bound : (S.card:ℝ) ≤ m := by unfold m; exact_mod_cast count
  have gap : (S.card:ℝ)-1 ≤ max 0 (m-1) := (sub_le_sub bound le_rfl).trans (le_max_right _ _)
  have prem := mul_le_mul_of_nonneg_left gap (mul_nonneg pos hh.1.le)
  unfold S m at prem
  linarith only [pr,prem,mate_saves W i]

end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.pay_blocks
