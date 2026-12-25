import Reservations.CloudExteriorFit
import Reservations.CloudExteriorRange
import Reservations.CloudExteriorMean

/-! Exterior calculation at the uniform threshold. The approximation is
only charged once, while the other half of the numerical allowance is
reserved for rounding the retention table. -/
noncomputable section
namespace Reservations.Exterior.Trees
open Finset TSPGap RecursiveTSP.Pricing Exchange
open scoped Classical
set_option maxHeartbeats 1500000
variable {n : ℕ} {c x : Vec (n+1)} {D : Finset (Shore (n+1))}
    {lam δ : ℝ} (L : RegionList c x D) (hx : x ∈ subtourLP (n+1)) (hl : 0 ≤ lam)

theorem RegionList.objective_bounds (hn : 2 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) (T : Sample n) (i j : RootLabel n) :
    0 ≤ L.objective hx hl δ T i j ∧ L.objective hx hl δ T i j ≤ (n:ℝ)+1 := by
  have low : TourAt c (L.objective hx hl δ T i j) := L.hit_tour T i j hx hl hn hc hd hd'
  obtain ⟨_,w,_,hw⟩ := low
  constructor
  · apply le_trans _ hw
    refine List.sum_nonneg ?_
    intro v hv
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hv
    exact hc.nonneg e
  · exact (sub_le_self _ (sum_nonneg (fun P _ => L.local_nonneg hx hl hd hd' P T i j))).trans
      (sample_cost_half hc hx unit T i j)

theorem fitted_accuracy (hn : 2 ≤ n) {y : Edge n → ℝ} (μ : TreeDist n y)
    (hμ : IsMaxEntropyLimit μ) {find : List (Edge n) → Option (Edge n)}
    (detect : Detects hn μ find) (f : Sample n → RootLabel n → RootLabel n → ℝ)
    (bounds : ∀ T i j, 0 ≤ f T i j ∧ f T i j ≤ (n:ℝ)+1) :
    splitMean hx (fitted hn find) f ≤ splitMean hx (asLaw μ) f + (Column.precision:ℝ)/2 := by
  let r := rootLaw hx
  let a := fun T => r.avg (fun i => r.avg (f T i))
  have h (T) : 0 ≤ a T ∧ a T ≤ (n:ℝ)+1 := by
    constructor
    · have t := r.avg_mono (f := fun _ => 0) (g := fun i => r.avg (f T i))
        (fun i => by
          have t := r.avg_mono (f := fun _ => 0) (g := f T i) (fun j => (bounds T i j).1)
          rwa [r.avg_const] at t)
      rwa [r.avg_const] at t
    · have t := r.avg_mono (f := fun i => r.avg (f T i)) (g := fun _ => (n:ℝ)+1)
        (fun i => by
          have t := r.avg_mono (f := f T i) (g := fun _ => (n:ℝ)+1) (fun j => (bounds T i j).2)
          rwa [r.avg_const] at t)
      rwa [r.avg_const] at t
  have err := (fitted hn find).avg_difference (asLaw μ) a 0 ((n:ℝ)+1) h
  have tv := (fit_spec hn μ hμ detect).2
  rw [sub_zero] at err
  apply sub_le_iff_le_add'.mp
  apply err.trans
  apply (mul_le_mul_of_nonneg_right tv (by positivity : 0 ≤ (n:ℝ)+1)).trans
  rw [← div_div, div_mul_cancel₀ _ (by positivity)]
  norm_num [Column.precision]

end Reservations.Exterior.Trees

namespace Reservations.Bands.Schedules
open Finset TSPGap RecursiveTSP.Pricing
open Exterior.Exchange Exterior.Trees
open scoped Classical
set_option maxHeartbeats 2000000
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    (H : Schedules d hx)

def singleExit := H.regionList.objective hx lambdaExt_nonneg Column.delta

theorem single_exit_tour (hn : 2 ≤ n) (hc : IsMetric c)
    (T : Sample n) (i j : RootLabel n) : TourAt c (H.singleExit T i j) :=
  H.regionList.hit_tour T i j hx lambdaExt_nonneg hn hc
    (by norm_num [Column.delta]) (by norm_num [Column.delta])

theorem single_exit_mean (hn : 2 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1)
    {find : List (Edge n) → Option (Edge n)}
    (detect : ∀ μ : TreeDist n (internal x), Detects hn μ find)
    {z : ℝ} (paid : H.Priced z) :
    splitMean hx (fitted hn find) H.singleExit ≤
      3/2 - z + (Column.precision:ℝ)/2 + (Collection.extMultiplier:ℝ)*Grid.missingMass c x d.u := by
  obtain ⟨μ,hμ,f,rows,hz⟩ := paid
  have h := H.grid_mean hc μ hμ f rows
  rw [unit] at h
  have err := fitted_accuracy hx hn μ hμ (detect μ) H.singleExit
    (H.regionList.objective_bounds hx lambdaExt_nonneg hn hc unit
      (by norm_num [Column.delta]) (by norm_num [Column.delta]))
  apply err.trans
  unfold singleExit
  linarith only [h,hz]

/-- If the exterior price test fails, the chosen outcome itself already
has a tour witness at the required price. No minimization over all tours
is used in the comparison. -/
theorem single_exit_choice (hn : 2 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1)
    {find : List (Edge n) → Option (Edge n)}
    (detect : ∀ μ : TreeDist n (internal x), Detects hn μ find)
    {z : ℝ} (paid : H.Priced z)
    {T : Sample n} {i j : RootLabel n}
    (chosen : H.singleExit T i j ≤ splitMean hx (fitted hn find) H.singleExit) :
    z + (Column.precision:ℝ)/2 ≤
      3/2-uniform+Column.precision+(Collection.extMultiplier:ℝ)*Grid.missingMass c x d.u ∨
      H.singleExit T i j < uniform ∧ TourAt c (H.singleExit T i j) := by
  have h := chosen.trans (H.single_exit_mean hn hc unit detect paid)
  exact or_iff_not_imp_left.mpr (fun no => ⟨by linarith only [h,no],H.single_exit_tour hn hc T i j⟩)

end Reservations.Bands.Schedules
#print axioms Reservations.Bands.Schedules.single_exit_choice
