import Reservations.GridCost
import Reservations.Collection
import RecursiveTSP.Ratio

/-!
# Exterior savings in the global units

On each shifted hierarchy the moderate-mass and all-size tests are
unconditional upper bounds on the optimum tour cost. In particular
a normalized instance outside the desired bound must have small
moderate mass for every full removal schedule. An additional comparison
uses the paper's endpoint tests and the common missing-mass allowance.
-/
noncomputable section
namespace Reservations.Bands.Schedules
open Finset TSPGap RecursiveTSP Column
open Exterior.Exchange Exterior.Trees
open scoped Classical
set_option maxHeartbeats 1800000
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {R : Region d} {A B : Piece (n+1)} (H : Schedules d hx)

def middle (R : Region d) := (H.localPlan R).candidates.filter fun U =>
  Fin.last n ∉ R.P ∧ cutSum x R.P - 2 ≤ 0.10 ∧ cutSum x U - 2 ≤ 0.30 ∧
  0.20 ≤ R.outer U ∧ R.outer U ≤ 0.80

def middleMass := ∑ R : Region d, R.price *
  ∑ U ∈ H.middle R, min (R.outer U) (1-R.outer U)

def exteriorTest := ∑ Q ∈ d.nodes, H.regionList.test Q

theorem middle_eq (R : Region d) : H.regionList.moderate R.P = H.middle R := by
  by_cases h : Fin.last n ∈ R.P
  · have he : H.tested R.P = ∅ := by
      unfold tested
      split
      · rename_i he; exact (he.choose_spec.2 h).elim
      · rfl
    change (H.tested R.P).filter _ = _
    simp [he,middle,h]
  · change (H.tested R.P).filter _ = _
    rw [H.tested_eq R h]
    simp only [middle,h,not_false_eq_true,true_and]
    rfl

theorem middle_total :
    ∑ Q ∈ d.nodes, H.regionList.weight Q = H.middleMass := by
  let f := fun R : Region d => R.price *
    ∑ U ∈ H.middle R, min (R.outer U) (1-R.outer U)
  have eq (Q) : H.regionList.weight Q = d.atNode f Q := by
    by_cases h : ∃ R : Region d, R.P = Q
    · obtain ⟨R,rfl⟩ := h
      rw [RegionList.weight,H.middle_eq,H.region_price,atNode_eq]
      unfold f
      rw [mul_sum]
      rfl
    · have h0 : H.regionList.price Q = 0 := by
        change d.atNode Region.price Q = _
        simp [atNode,h]
      simp [RegionList.weight,h0,atNode,h]
  rw [sum_congr rfl (fun Q _ => eq Q),atNode_sum]
  rfl

theorem grid_target (hn : 2 ≤ n) (hc : IsMetric c)
    (massive : lpCost c x ≤ 128*H.middleMass ∨
      (Column.margin:ℝ)*lpCost c x ≤ H.exteriorTest) : DraftTour c x := by
  rcases massive with h|h
  · exact H.target hn hc (by rwa [H.middle_total])
  · exact H.regionList.price_target hn hc hx h

theorem price_obstruction (hn : 2 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1) :
    H.exteriorTest ≤ 3/2-tourOpt c ∧ 0.0129*H.middleMass ≤ 3/2-tourOpt c := by
  have hr : H.regionList.ρ ≤ 0.073 := by change (rho:ℝ) ≤ _; norm_num [rho]
  have h := tourOpt_le hc (H.regionList.price_tour hn hc hx)
  have hm := tourOpt_le hc (H.regionList.moderate_tour hn hc hx hr)
  rw [unit] at h hm
  rw [H.middle_total] at hm
  unfold exteriorTest
  constructor <;> linarith

theorem hard_case (hn : 2 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1)
    (hard : 3/2 - tourOpt c < (Column.margin:ℝ)) :
    H.exteriorTest < (Column.margin:ℝ) ∧ H.middleMass < 1/128 := by
  obtain ⟨full,mid⟩ := H.price_obstruction hn hc unit
  exact ⟨full.trans_lt hard,by linarith only [margin_small,mid,hard]⟩

def lambdaExt : ℝ := 1/(2-(Column.theta:ℝ))

theorem lambdaExt_nonneg : 0 ≤ lambdaExt := by norm_num [lambdaExt,Column.theta]

def Priced (z : ℝ) : Prop :=
  ∃ μ : TreeDist n (internal x), IsMaxEntropyLimit μ ∧
    ∃ f : Region d → ℝ,
      (∀ R, H.regionList.Row hx lambdaExt_nonneg (Column.delta:ℝ) μ R.P (f R)) ∧
      z ≤ ∑ R, f R

theorem multiplier :
    (Collection.extMultiplier:ℝ) = (Column.delta:ℝ)*lambdaExt/42 := by
  norm_num [Collection.extMultiplier,lambdaExt,Column.delta,Column.theta]

theorem exterior_ledger (hn : 2 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1)
    {z : ℝ} (paid : H.Priced z) :
    z ≤ 3/2-tourOpt c + (Column.precision:ℝ) +
      (Collection.extMultiplier:ℝ)*Grid.missingMass c x d.u := by
  obtain ⟨μ,hμ,f,rows,hz⟩ := paid
  have ht := tourOpt_le hc (H.grid_cost hn hc lambdaExt_nonneg
    (show 0 ≤ (Column.delta:ℝ) by norm_num [Column.delta]) (by norm_num [Column.delta])
    μ hμ f rows)
  rw [unit] at ht
  rw [multiplier]
  have hp : 0 ≤ (Column.precision:ℝ) := by norm_num [Column.precision]
  linarith only [ht,hz,hp]

end Reservations.Bands.Schedules
