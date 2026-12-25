import Reservations.SpokeAdvanceBacklinks
import Reservations.SpokeAdvanceMargin
import Reservations.SpokeAdvanceAverage
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! A site-by-site payment bound after averaging. The retained pair
edge and principal attachment pay their actual remaining window widths.
Only unselected steps following selected steps in the same region enter. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.PriorityRefund
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Incidence Incidence.Plan PriceIntervals
set_option maxHeartbeats 2700000
set_option maxRecDepth 8800
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {h : ℝ} {j : ℤ} {i : Fin L.m}
  (J : Finset ℤ) (A : ∀ j, Board L j) (hh : h ∈ Set.Ioc 0 0.07204)
  (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T) (W : Realized L T)
local notation "δ" => Windows.clipped d
local notation "μ" => Windows.floorPrice d

def payable (i : Fin L.m) (j : ℤ) (h : ℝ) :=
  min (μ j * h * (L.step i).increase (L.site i)) (capped W i j h)

def secondaryBill (h : ℝ) := ∑ j ∈ J, ∑ i ∈ exposed A j, payable W i j h

private theorem sum_support {ι : Type} (S : Finset ι) (f : ι → ℝ → ℝ) (k : ℝ)
    (hyp : ∀ i, ∃ m : ℝ, ∀ t : ℝ, f i t ≤ m*(t-k) + f i k) :
    ∃ m : ℝ, ∀ t : ℝ, (∑ i ∈ S, f i t) ≤ m*(t-k) + ∑ i ∈ S, f i k := by
  choose m ok using hyp
  refine ⟨∑ i ∈ S, m i,fun t => ?_⟩
  rw [sum_mul,←sum_add_distrib]
  exact sum_le_sum fun i _ => ok i t

private theorem width_support (e : Label n) (j : ℤ) (k : ℝ) :
    ∃ m : ℝ, ∀ t : ℝ, m*(t-k) + max 0 (ceiling d j k - δ e) ≤ max 0 (ceiling d j t - δ e) := by
  rcases le_total 0 (ceiling d j k - δ e) with a|a
  · refine ⟨μ j,fun t => ?_⟩
    rw [max_eq_right a]
    refine le_trans (le_of_eq ?_) (le_max_right _ _)
    rw [ceiling,ceiling]
    ring
  exact ⟨0,fun t => by rw [zero_mul,zero_add,max_eq_left a]; exact le_max_left ..⟩

private theorem payable_support (i : Fin L.m) (j : ℤ) (k : ℝ) :
    ∃ m : ℝ, ∀ t : ℝ, payable W i j t ≤ m*(t-k) + payable W i j k := by
  let q : ℝ := (L.step i).increase (L.site i)
  rcases le_total (μ j*k*q) (capped W i j k) with a|a
  · refine ⟨μ j*q,fun t => ?_⟩
    rw [payable,payable,min_eq_left a]
    exact (min_le_left _ _).trans_eq (by unfold q; ring)
  obtain ⟨p,left⟩ := width_support (d:=d) (W.plan.a i) j k
  obtain ⟨r,right⟩ := width_support (d:=d) (W.plan.b i) j k
  refine ⟨μ j * (1+2*(L.trial i).b) - p * (L.trial i).b - r,fun t => ?_⟩
  rw [payable,payable,min_eq_right a]
  refine (min_le_right _ _).trans ?_
  unfold capped
  linarith only [mul_le_mul_of_nonneg_right (left t) (L.nonnegative i).2.2.1,right t]

theorem secondary_support (k : ℝ) :
    ∃ m : ℝ, ∀ t : ℝ, secondaryBill J A W t ≤ m*(t-k) + secondaryBill J A W k :=
  sum_support J (fun j t => ∑ i ∈ exposed A j, payable W i j t) k fun j =>
    sum_support (exposed A j) (fun i => payable W i j) k (fun i => payable_support W i j k)

variable [NeZero n]
local notation "𝑋" => total J A hh hT W

theorem fee_capped :
    FinalRefund.feeBound J A hh hc hT W ≤ secondaryBill J A W h := by
  apply (fee_secondary J A hh hc hT W).trans
  refine sum_le_sum fun j hj => ?_
  rw [exposed,sum_filter]
  refine sum_le_sum fun i hi => ?_
  have off := mem_compl.mp hi
  split
  next hit =>
    obtain ⟨k,hk,id,_⟩ := hit
    have lev : (L.site i).level = j := by rw [←id];exact (A j).level _ hk
    have nb : W.plan.b i ∉ 𝑋 j := fun gone =>
      off (FinalRefund.selected A hh j (principal_paid J A hh hT W hj gone))
    refine le_min ?_ (debit_capped J A hh hc hT W lev (mate_retained J A hh hT W i j) nb)
    simpa only [ite_eq_right nb,add_zero] using debit_bound J A hh hT W i j
  next no =>
    exact le_of_eq (sum_eq_zero fun e he => ite_eq_right (fun st =>
      no (responsible J A hh hT W he st off)))

omit [NeZero n] in
theorem mean_capped {events : Finset ℝ} (P : Spokes.Partition events)
    {f : Cell → ℝ} (pay : ∀ t ∈ P.cells, f t ≤ secondaryBill J A W (cutoff t)) :
    meanPayment P f ≤ secondaryBill J A W meanHeight := by
  obtain ⟨m,upper⟩ := secondary_support J A W meanHeight
  have bound := meanPayment_le P (f:=f) (a:=m) (b:=secondaryBill J A W meanHeight - m*meanHeight)
    (fun t ht => (pay t ht).trans ((upper _).trans_eq (by ring)))
  exact bound.trans_eq (by ring)

end Reservations.Assembly.Discount.Cutoff.PriorityRefund
#print axioms Reservations.Assembly.Discount.Cutoff.PriorityRefund.fee_capped
#print axioms Reservations.Assembly.Discount.Cutoff.PriorityRefund.mean_capped
