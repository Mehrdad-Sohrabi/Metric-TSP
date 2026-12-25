import Reservations.CloudWallBatchRates
import Reservations.CloudKruskalBenchmark
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The reference cost of a batch separates the ordinary slots and the
active charges. The original principal saving pays the reference term
at each connector, irrespective of its orientation. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Batch
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
set_option maxHeartbeats 3100000
set_option maxRecDepth 9000
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
local notation "κ" => Windows.clipped d

section Prices
variable (B : Batch W)

theorem split_cost (f : Fin L.m → ℝ) :
    (∑ i, f i) = (∑ j, f (B.keep j)) + ∑ l, f (B.pick l) := by
  have keep_image : univ.image B.keep = B.sitesᶜ := by
    ext i
    rw [mem_image]
    constructor
    · rintro ⟨j,_,rfl⟩; exact B.sitesᶜ.orderEmbOfFin_mem rfl _
    intro h
    obtain ⟨j,hj⟩ : ∃ j, B.keep j = i := (B.sitesᶜ.range_orderEmbOfFin rfl).ge h
    exact ⟨j,mem_univ _,hj⟩
  rw [← sum_image B.forward.injective.injOn,← sum_image B.reverse.injective.injOn,
    keep_image,B.image,add_comm (∑ i ∈ B.sitesᶜ, f i),sum_add_sum_compl]

theorem reference_paid (A : Finset (Fin L.m)) (ext : Fin L.m → Label (n+1))
    (l : Fin B.sites.card) :
    (κ) (W.plan.a (B.pick l)) + L.adjustedUnit (B.pick l) * (1-(L.step (B.pick l)).rate x) ≤
      (κ) (W.row A ext (B.pick l)).mate + (κ) (W.row A ext (B.pick l)).link -
        (W.row A ext (B.pick l)).saving := by
  let i := B.pick l
  have hi : L.Principal i := (direct_off L (B.inc _ (B.mem l)).1.2.1).1
  have eq : W.row A ext (B.pick l) = Slot.original W i := ite_eq_left hi
  rw [eq,Slot.original_save]
  change (κ) (W.plan.a i) + L.adjustedUnit i * (1-(L.step i).rate x) ≤
    (κ) (W.plan.a i) + (κ) (W.plan.b i) - _
  have cap : W.plan.oldIncome x (κ) i ≤ save ((L.step i).rate x)
      ((κ) (W.plan.alt i)) ((κ) (W.plan.b i)) := by
    rw [rate_trial,← W.rate]
    exact min_le_right _ _
  obtain ⟨sa,sb⟩ := W.second_window i
  obtain ⟨ra,rb⟩ := W.repair_window i
  have floor : L.adjustedUnit i ≤ min ((κ) (W.plan.b i)) ((κ) (W.plan.alt i)) :=
    le_min (d.adjusted_window sa sb).1 (d.adjusted_window ra rb).1
  have high : (L.step i).rate x ≤ 1 := by rw [rate_trial]; exact rate_ceiling L i
  unfold Incidence.Plan.oldIncome Incidence.save at cap
  linarith only [cap,mul_le_mul_of_nonneg_left floor (sub_nonneg.mpr high)]
end Prices

namespace Flexible
variable {B : Batch W} {full : ∀ R, (L.localPlan R).Full}
  {lev : Fin L.m → ℕ} {ext : Fin L.m → Label (n+1)}
  (V : B.Flexible full lev ext) (a : Fin B.sites.card → Action)
local notation "C" => V.certified a
local notation "A" => B.active a
local notation "rowAt" => W.row A ext
local notation "Q" => V.omitted a

theorem benchmark (h : ℝ) (F : Finset (Fin L.m))
    (hT : Bands.Greedy L.priorityKey T) (hc : IsMetric c) (valid : L.CablesValid A ext)
    (sub : Q ⊆ W.baseTree)
    (paid : (∑ i ∈ A, L.adjustedUnit i * (1 + h)) ≤
      (∑ e ∈ Q, κ e) + ∑ i, 1.07204 * L.adjustedUnit i * ((W.shed A ext i).card:ℝ)) :
    (C).orders.benchmark x (κ) (B.rates full F h) ≤
      W.plan.oldPrice x (κ) + ∑ i, if L.Principal i then 0 else W.balance i + W.unspent i := by
  apply le_trans _ (W.dynamic_benchmark hT hc valid h sub paid)
  have active :
      (∑ i ∈ A, L.adjustedUnit i * (1 + h)) =
      ∑ l, if l ∈ activeOf a then L.adjustedUnit (B.pick l) * (1 + h) else 0 := by
    rw [Batch.active,sum_image B.reverse.injective.injOn,← sum_filter,
      filter_mem_eq_inter,univ_inter]
  have costs := sum_le_sum (s:=univ) fun l _ => B.reference_paid (A) ext l
  have ordinary : cost (κ) (C).orders.remainder =
      cost (κ) (W.starting A ext Q) +
        (∑ j, (κ) (rowAt (B.keep j)).mate) + ∑ j, (κ) (rowAt (B.keep j)).link := by
    rw [ConnectorsR.remainder,cost_add,cost_add,cost_copies,cost_copies]
    rfl
  have reference (l : Fin B.sites.card) :
      (C).orders.reference (κ) (B.rates full F h) l =
      (κ) (W.plan.a (B.pick l)) + L.adjustedUnit (B.pick l) * (1-(L.step (B.pick l)).rate x) +
      if l ∈ activeOf a then L.adjustedUnit (B.pick l) * (1+h) else 0 := rfl
  have savings (j : Fin B.sitesᶜ.card) :
      both ((C).plan.rate x j) ((κ) ((C).plan.alt j)) ((κ) ((C).plan.a j))
        ((κ) ((C).plan.b j)) = (rowAt (B.keep j)).saving := rfl
  rw [ConnectorsR.benchmark,ordinary,active,
    B.split_cost (fun i => (κ) (rowAt i).mate + (κ) (rowAt i).link - (rowAt i).saving)]
  simp only [reference,savings,sum_add_distrib,sum_sub_distrib] at costs ⊢
  linarith only [costs]

end Flexible
end Reservations.Assembly.Discount.Cutoff.Batch
#print axioms Reservations.Assembly.Discount.Cutoff.Batch.Flexible.benchmark
