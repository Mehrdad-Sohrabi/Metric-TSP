import Reservations.WallNet
import Reservations.SiteRootClear
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
An exact comparison with the site-ranked ordinary process. The
difference of terminal shares is signed, allowing gains in one
direction to pay for losses elsewhere. Only the integrated cost of
the actual special decisions is added to the ordinary site estimate.
-/
noncomputable section
namespace Reservations.Laminar.ChainWalls
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins HeadSite HeadT1
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {T K₀ : Finset (Label n)} (hn : 0 < n) (C : ChildTrees d)
  (L : d.Schedules hx) (hc : IsMetric c) (ht : IsKruskal (-c) K₀) (hT : IsKruskal (-c) T)
  (root : Fin n) (rule : RetRule n)
  (fee : (Finset (Fin n) → Prop) → Finset (Finset (Fin n)) → ℝ)
local notation "E" => everyEdge d hx
local notation "W" => siteWeights C L hc ht (T:=T) root
local notation "M" => shares C (E) hc ht (T:=T) root
local notation "guided" => (fun j b => guide d (M j b))
local notation "lossAt" => chainLoss hn C (E) hc ht (T:=T)
local notation "att" => attachmentTotal C L hc ht (T:=T)
local notation "oldNet" => net hn C L hc ht (T:=T) root rule fee

/-- If the actual largest-share chain carries more mass, credit the gain. -/
def offset (z : ℝ) :=
  lossAt (procKeep x root rule z) (guided) root - lossAt (procKeep x root rule z) (W) root

local notation "diff" => offset hn C L hc ht (T:=T) root rule

theorem offset_integrable :
    IntervalIntegrable (diff) MeasureTheory.volume 0 1 := by
  have step (f : ℝ → ℝ) (nn : ∀ t, 0 ≤ f t) :
      IntervalIntegrable (fun z => f (diff z)) MeasureTheory.volume 0 1 := by
    have falls : Retention.FallsBetween (keepBreaks x root) (fun z => f (diff z)) := by
      intro z w _ zw _ free
      change f (diff w) ≤ f (diff z)
      unfold offset
      rw [procKeep_const x root rule zw free]
    exact falls.integrable fun _ _ => nn _
  have eq : (diff) = fun z => max 0 (diff z) - max 0 (-(diff z)) := by
    funext z
    rcases le_total 0 (diff z) with h|h
    · rw [max_eq_right h,max_eq_left (neg_nonpos.mpr h),sub_zero]
    · rw [max_eq_left h,max_eq_right (neg_nonneg.mpr h),zero_sub,neg_neg]
  rw [eq]
  exact (step (fun t => max 0 t) (fun _ => le_max_left _ _)).sub
    (step (fun t => max 0 (-t)) (fun _ => le_max_left _ _))

theorem offset_le (z : ℝ) :
    diff z ≤ switchTotal hn C L hc ht (T:=T) root z := by
  refine le_trans ?_ (diverted_le hn C L hc ht (T:=T) root rule z)
  unfold offset chainLoss diverted
  rw [← sum_sub_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun b _ => ?_
  have cancel (a b c : ℝ) : (a - b) - (a - c) = c - b := by ring
  rw [← mul_sub,cancel]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) (((C.fullPrescription T).links (E) hc ht).pos _)

theorem offset_average :
    (∫ z in (0:ℝ)..1, diff z) ≤ switchMean hn C L hc ht (T:=T) root := by
  obtain ⟨hi,hb⟩ := switch_average hn C L hc ht (T:=T) root
  exact (intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    (offset_integrable hn C L hc ht (T:=T) root rule) hi
    (fun z _ => offset_le hn C L hc ht (T:=T) root rule z)).trans hb

def signedNet (z : ℝ) := oldNet z + diff z

local notation "charge" => signedNet hn C L hc ht (T:=T) root rule fee

theorem signedNet_le (nn : ∀ K S, 0 ≤ fee K S) :
    (∫ z in (0:ℝ)..1, charge z) ≤
      switchMean hn C L hc ht (T:=T) root + (∫ z in (0:ℝ)..1, oldNet z) := by
  unfold signedNet
  rw [intervalIntegral.integral_add (net_integrable hn C L hc ht (T:=T) root rule fee nn)
    (offset_integrable hn C L hc ht (T:=T) root rule),add_comm]
  exact add_le_add (offset_average hn C L hc ht (T:=T) root rule) le_rfl

theorem signedNet_run (z : ℝ) :
    running hn C L hc ht hT root rule fee z =
      lossAt (initKeep x root (Retention.eta z)) (W) root - att + charge z := by
  unfold running signedNet net saved offset
  rw [pool_loss hn C L hc ht hT root rule z]
  ring

theorem signedNet_estimate (hn2 : 2 ≤ n) (nn : ∀ K S, 0 ≤ fee K S) :
    (∫ z in (0:ℝ)..1, amount hn C L hc ht hn2 hT root rule fee z) ≤
      rootNeed hn C L hc ht (T:=T) root +
        (∫ z in (0:ℝ)..1, charge z) := by
  have main := prefixTotal_integrable hn C (E) hc ht (T:=T) (W) root
  have fixed := intervalIntegrable_const (a := (0:ℝ)) (b := (1:ℝ))
    (μ := MeasureTheory.volume) (c := att)
  have correction : IntervalIntegrable (charge) MeasureTheory.volume 0 1 :=
    (net_integrable hn C L hc ht (T:=T) root rule fee nn).add
      (offset_integrable hn C L hc ht (T:=T) root rule)
  have dom (z : ℝ) (_ : z ∈ Set.Ioo (0:ℝ) 1) :
      running hn C L hc ht hT root rule fee z ≤
        prefixTotal hn C (E) hc ht (T:=T) (W) root z - att + charge z := by
    rw [signedNet_run]
    exact add_le_add (sub_le_sub (chainLoss_le_prefixTotal hn C (E) hc ht (T:=T) (W) root z)
      le_rfl) le_rfl
  have cap := mean_bound hn C L hc ht hn2 hT root rule fee nn
    (f:=fun z => prefixTotal hn C (E) hc ht (T:=T) (W) root z - att + charge z)
    ((main.sub fixed).add correction) dom
  rw [intervalIntegral.integral_add (main.sub fixed) correction,
    intervalIntegral.integral_sub main fixed,intervalIntegral.integral_const,
    sub_zero,one_smul] at cap
  have loss := prefixTotal_integral_le hn C (E) hc ht (T:=T) (W) root
  rw [prefixCost_eq] at loss
  rw [attachment_members] at cap
  unfold rootNeed
  simp only [rootOpening,mul_sub,sum_sub_distrib]
  linarith only [cap,loss,root_clear C L hc ht (T:=T) root]

end Reservations.Laminar.ChainWalls
#print axioms Reservations.Laminar.ChainWalls.signedNet_estimate
#print axioms Reservations.Laminar.ChainWalls.signedNet_le
