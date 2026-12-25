import Reservations.Retention
import Reservations.SiblingTotals

/-!
# Restrict the remaining graph construction to hard normalized instances

An instance on which the advertised estimate fails would have to defeat
every disjoint family of the checked exterior exchanges. These inequalities
use the same optimum as the price ledger. The requirement to produce a
retention sweep and a matching budget allocation remains open.
-/
noncomputable section
namespace Reservations.Regional
open TSPGap RecursiveTSP Column Exterior.Trees
set_option maxHeartbeats 1800000

variable {n : ℕ}

def Necessary (c x : Vec (n+1)) (ε : ℝ) : Prop :=
  (∀ (I : Type) [Fintype I] (d : I → Candidate c x),
    (∀ i j, i ≠ j → Disjoint (d i).P (d j).P) →
      (∑ i, (d i).clippedSaving) ≤ ε) ∧
  (∀ (I K : Type) [Fintype K] (d : I → Candidate c x) (B : Siblings d K),
    (∑ k, (1/21:ℝ) * ∑ i ∈ B.block k, (d i).tailCredit) ≤ ε)

def NoLargeFamily : ∀ n, Vec n → Vec n → ℝ → Prop
  | 0, _, _, _ => True
  | n+1, c, x, ε => Necessary (n := n) c x ε

/-- Two families of necessary inequalities for any normalized metric.
They include an unlimited number of pairwise disjoint regions. -/
theorem necessary (hn : 3 ≤ n) {c x : Vec n}
    (hc : IsMetric c) (hx : x ∈ subtourLP n) (unit : lpCost c x = 1) :
    NoLargeFamily n c x (3/2-tourOpt c) := by
  cases n with
  | zero => exact True.intro
  | succ n =>
    constructor
    · intro I _ d sep
      have h := tourOpt_le hc (disjoint_tour d (by omega) hc hx sep)
      rw [unit] at h
      linarith
    · intro I K _ d B
      have h := tourOpt_le hc (B.regional_tour (by omega) hc hx)
      rw [unit] at h
      linarith

/-- Still to be proved. In addition to the savings from the MST and all the
checked exterior regions, the covering estimates are needed only for a
regular rational price shift meeting the common integral criterion. -/
def Remaining : Prop :=
  ∀ {n : ℕ} (large : 9957 ≤ n) (c x : Vec n)
    (hc : IsMetric c) (hx : x ∈ subtourLP n), RationalData c → RationalData x →
    ∀ (unit : lpCost c x = 1) (T : Finset (Label n)) (ht : IsKruskal (-c) T),
    9956 ≤ (T.filter fun e => 0 < c e).card →
    1-(Column.margin:ℝ) < ∑ e ∈ T, c e →
    (∃ ε : ℝ, ε < (Column.margin:ℝ) ∧ NoLargeFamily n c x ε) →
    let g := (Grid.metricData (by omega) hc hx unit ht).shifts
    ∀ s : ℚ, (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ) → (s:ℝ) ∉ g.events →
      gridObjective g.H g.D g.residual s < shiftLimit (1-∑ e ∈ T, c e) →
      ∃ (a : Retention.Sweep c g s) (r : Fin n), Grid.Allocation hc x r s a.weights

variable {c x : Vec n}

theorem normalized (build : Remaining) (hn : 3 ≤ n)
    (hc : IsMetric c) (hx : x ∈ subtourLP n) (rc : RationalData c)
    (rx : RationalData x) (h1 : lpCost c x = 1) : TourAt c uniform := by
  have unit : uniform * lpCost c x = uniform := by rw [h1,mul_one]
  by_cases hs : n ≤ 9956
  · exact unit ▸ small_uniform hn hc hx hs
  obtain ⟨T,ht⟩ := exists_isKruskal (by omega : 2 ≤ n) (-c)
  by_cases hT : (T.filter fun e => 0 < c e).card ≤ 9955
  · exact unit ▸ sparse_uniform hn hc hx ht hT
  by_cases hm : (∑ e ∈ T, c e) ≤ 1-(Column.margin:ℝ)
  · exact unit ▸ cheap hn hc hx ht.1 (by rw [h1]; linarith)
  by_cases low : 3/2-tourOpt c < (Column.margin:ℝ)
  swap
  · obtain ⟨v,w,hw,he⟩ := attained hn hc hx
    exact ⟨v,w,hw,by unfold uniform; linarith⟩
  let g := (Grid.metricData hn hc hx h1 ht).shifts
  obtain ⟨s,hi,he,good⟩ := g.choose
  obtain ⟨a,r,alloc⟩ := build (by omega) c x hc hx rc rx h1 T ht (by omega)
    (lt_of_not_ge hm) ⟨_,low,necessary hn hc hx h1⟩ s hi he good
  obtain ⟨b⟩ := a.atShift hn hc hx h1 ht.1 (alloc.budget hn hc hx h1 ht)
  exact b.finish good
/-- Normalize a positive rational instance and undo the scaling on the
actual edge list of the cycle. -/
theorem rational (build : Remaining) (hn : 3 ≤ n)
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
    simp only [div_mul_eq_mul_div, ← Finset.sum_div]
    exact div_self hp.ne'
  have rd : RationalData d := by
    choose a ha using rc
    choose b hb using rx
    refine fun e => ⟨a e / ∑ f ∈ edgeFinset n, a f * b f, ?_⟩
    simp only [d, lpCost, ha, hb, Rat.cast_div, Rat.cast_sum, Rat.cast_mul]
  obtain ⟨v,w,hw,ub⟩ := normalized build hn hd hx rd rx one
  have scale : tourCost d w = tourCost c w / lpCost c x := by
    unfold tourCost
    rw [← List.sum_toFinset _ hw.isCycle.isTrail.edges_nodup,
      ← List.sum_toFinset _ hw.isCycle.isTrail.edges_nodup, Finset.sum_div]
  rw [scale] at ub
  exact ⟨v,w,hw,(div_le_iff₀ hp).mp ub⟩

theorem round (build : Remaining) (hn : 3 ≤ n)
    (hc : IsMetric c) (hx : x ∈ subtourLP n) : TourAt c (uniform * lpCost c x) :=
  real_of_rational uniform (fun _ _ => rational build hn) hc hx

theorem draft (build : Remaining) (hn : 3 ≤ n)
    (hc : IsMetric c) (hx : x ∈ subtourLP n) : DraftTour c x :=
  strict_of_uniform hc hx (round build hn hc hx)

theorem gap (build : Remaining) : integralityRatio Set.univ < advertised :=
  lt_of_le_of_lt (ratio_le uniform_pos.le (fun _ _ hn _ hc =>
    RoundsAt.opt (fun _ hx => round build hn hc hx) hn hc uniform_pos)) uniform_lt
end Reservations.Regional
