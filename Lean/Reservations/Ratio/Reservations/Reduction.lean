import Reservations.Branches
import Reservations.Collection
import Reservations.MetricGrid
import RecursiveTSP.Ratio

/-!
# Reduction to the missing graph construction

The universal hypothesis 'Construction' is a *remaining obligation*.
It is used only on normalized rational instances for which even the best
tree saving is small. The real extension and the strict margin are proved
below. There is no assertion of polynomial running time in this module.
-/
noncomputable section
namespace Reservations
open Finset TSPGap RecursiveTSP Column
set_option maxHeartbeats 1800000

/-- The price data needed from the combinatorial argument for one shift.
The tour cost may be an upper bound, as long as a Hamiltonian tour attains it
or improves on it. -/
structure AtShift {n : ℕ} (c : Vec n) {Δ : ℝ} (g : ShiftData Δ) (s : ℚ) where
  ε : ℝ
  tour : TourAt c (3/2-ε)
  mst : Δ ≤ ε
  w : Weights
  grid : w.sum ≤ 2*g.H s
  F : ℝ
  before : Collection.Raw w ε (g.H s) (g.D s) (g.residual s) F
  cover : 3/2 - ε ≤ 2 - (p:ℝ) + debit +
    2*(p:ℝ)*(∫ x in (0:ℝ)..1, Analysis.retention (h0:ℝ) x) + (t:ℝ)*F

/-- An explicit proposition, with no inhabitant postulated or supplied.
This is the outstanding mathematical step for the pointwise theorem. -/
def Construction : Prop :=
  ∀ {n : ℕ} (large : 9957 ≤ n) (c x : Vec n)
    (hc : IsMetric c) (hx : x ∈ subtourLP n), RationalData c → RationalData x →
    ∀ (unit : lpCost c x = 1) (T : Finset (Label n)) (ht : IsKruskal (-c) T),
    9956 ≤ (T.filter fun e => 0 < c e).card →
    1-(Column.margin:ℝ) < ∑ e ∈ T, c e →
    let g := (Grid.metricData (by omega) hc hx unit ht).shifts
    ∀ s : ℚ, (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ) → (s:ℝ) ∉ g.events → Nonempty (AtShift c g s)

variable {n : ℕ} {c x : Vec n}

theorem AtShift.finish {Δ : ℝ} {g : ShiftData Δ} {s : ℚ} (a : AtShift c g s)
    (good : gridObjective g.H g.D g.residual s < shiftLimit Δ) : TourAt c uniform := by
  let b : Comparison a.ε :=
    ⟨a.w, peak, peak, peak, peak, g.H s, g.D s, g.residual s, Δ, a.F,
      _, le_rfl, le_rfl, le_rfl, le_rfl, a.grid, a.mst,
      a.before.bound, good.le, Analysis.retention_bound, a.cover⟩
  exact a.tour.mono b.normalized.1

theorem normalized_of_construction (build : Construction) (hn : 3 ≤ n)
    (hc : IsMetric c) (hx : x ∈ subtourLP n) (rc : RationalData c)
    (rx : RationalData x) (h1 : lpCost c x = 1) : TourAt c uniform := by
  have unit : uniform * lpCost c x = uniform := by rw [h1, mul_one]
  by_cases hs : n ≤ 9956
  · exact unit ▸ small_uniform hn hc hx hs
  obtain ⟨T,ht⟩ := exists_isKruskal (by omega : 2 ≤ n) (-c)
  by_cases hT : (T.filter fun e => 0 < c e).card ≤ 9955
  · exact unit ▸ sparse_uniform hn hc hx ht hT
  by_cases hm : (∑ e ∈ T, c e) ≤ 1-(Column.margin:ℝ)
  · exact unit ▸ cheap hn hc hx ht.1 (by rw [h1]; linarith)
  let g := (Grid.metricData hn hc hx h1 ht).shifts
  have all := build (by omega : 9957 ≤ n) c x hc hx rc rx h1 T ht
    (by omega) (lt_of_not_ge hm)
  obtain ⟨s,hi,he,good⟩ := g.choose
  obtain ⟨a⟩ := all s hi he
  exact a.finish good

/-- Normalize a positive rational instance and undo the scaling on the
actual edge list of the cycle. -/
theorem rational_of_construction (build : Construction) (hn : 3 ≤ n)
    (hc : IsMetric c) (hx : x ∈ subtourLP n) (rc : RationalData c)
    (rx : RationalData x) : TourAt c (uniform * lpCost c x) := by
  rcases (lp_nn hc hx).eq_or_lt with hz|hp
  · exact zero_cost hn hc hx hz.symm
  let d : Vec n := fun e => c e / lpCost c x
  have hd : IsMetric d := by
    refine ⟨fun e => div_nonneg (hc.nonneg e) hp.le, fun i j k => ?_⟩
    unfold d
    rw [← add_div]
    exact div_le_div_of_nonneg_right (hc.triangle i j k) hp.le
  have one : lpCost d x = 1 := by
    change (∑ e ∈ edgeFinset n, c e / lpCost c x * x e) = 1
    simp only [div_mul_eq_mul_div, ← sum_div]
    exact div_self hp.ne'
  have rd : RationalData d := by
    choose a ha using rc
    choose b hb using rx
    refine fun e => ⟨a e / ∑ f ∈ edgeFinset n, a f * b f, ?_⟩
    simp only [d, lpCost, ha, hb, Rat.cast_div, Rat.cast_sum, Rat.cast_mul]
  obtain ⟨v,w,hw,ub⟩ := normalized_of_construction build hn hd hx rd rx one
  have scale : tourCost d w = tourCost c w / lpCost c x := by
    unfold tourCost
    rw [← List.sum_toFinset _ hw.isCycle.isTrail.edges_nodup,
      ← List.sum_toFinset _ hw.isCycle.isTrail.edges_nodup, Finset.sum_div]
  rw [scale] at ub
  exact ⟨v,w,hw,(div_le_iff₀ hp).mp ub⟩

theorem real_of_construction (build : Construction) (hn : 3 ≤ n)
    (hc : IsMetric c) (hx : x ∈ subtourLP n) : TourAt c (uniform * lpCost c x) :=
  real_of_rational uniform (fun _ _ => rational_of_construction build hn) hc hx

theorem draft_of_construction (build : Construction) (hn : 3 ≤ n)
    (hc : IsMetric c) (hx : x ∈ subtourLP n) : DraftTour c x :=
  strict_of_uniform hc hx (real_of_construction build hn hc hx)

theorem gap_of_construction (build : Construction) : integralityRatio Set.univ < advertised :=
  lt_of_le_of_lt (ratio_le uniform_pos.le (fun _ _ hn _ hc =>
    RoundsAt.opt (fun _ hx => real_of_construction build hn hc hx) hn hc uniform_pos)) uniform_lt

/-- No construction hypothesis for these sizes. -/
theorem small_gap : integralityRatio (Set.Iic 9956) < advertised :=
  lt_of_le_of_lt (ratio_le uniform_pos.le (fun _ hs hn _ hc =>
    RoundsAt.opt (fun _ hx => small_uniform hn hc hx hs) hn hc uniform_pos)) uniform_lt

end Reservations
