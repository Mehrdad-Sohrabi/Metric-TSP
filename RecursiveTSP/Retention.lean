import RecursiveTSP.Bundles

/-!
# Independent reference tree and the five nonterminal tests

The retained set depends on R alone. Every retained charge is routed through
reference edges of its cut. Every edge sees five possible failure tests, each
with a local probability budget. Dual capacity, independence and the edge
marginals turn these inputs into the aggregate nonterminal bound.
-/

noncomputable section
namespace RecursiveTSP
open Finset TSPGap
variable {n : ℕ} {c x y r : Sym2 (Fin n) → ℝ}

namespace Retention
/-- Expected value respects order on the support. -/
theorem avg_mono (μ : TreeDist n y) {f g : Labels n → ℝ}
    (h : ∀ T, μ.prob T ≠ 0 → f T ≤ g T) : μ.expect f ≤ μ.expect g := by
  refine sum_le_sum fun T _ => ?_
  by_cases hT : μ.prob T = 0
  · simp [hT]
  exact mul_le_mul_of_nonneg_left (h T hT) (μ.prob_nonneg T)

/-- Finite Fubini for an arbitrary index type. -/
theorem avg_sum (μ : TreeDist n y) {ι : Type*} (I : Finset ι)
    (f : ι → Labels n → ℝ) :
    μ.expect (fun T => ∑ i ∈ I, f i T) = ∑ i ∈ I, μ.expect (f i) := by
  simp only [TreeDist.expect, mul_sum]
  exact sum_comm

/-- The exchange uses independent reference and sample laws. -/
theorem avg_swap (μ : TreeDist n y) (ν : TreeDist n r) (f : Labels n → Labels n → ℝ) :
    μ.expect (fun T => ν.expect (f T)) = ν.expect (fun R => μ.expect fun T => f T R) := by
  simp only [TreeDist.expect, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- Indicator expectations, with an arbitrary decidability instance. -/
theorem avg_indicator (μ : TreeDist n y) (k : Labels n → Prop) [DecidablePred k] (v : ℝ) :
    μ.expect (fun T => if k T then v else 0) = v * μ.probEvent k := by
  rw [TreeDist.expect, TreeDist.probEvent_eq_sum, mul_sum]
  refine sum_congr rfl fun T _ => ?_
  by_cases h : k T <;> simp [h, mul_comm]

/-- Assigning every cut a sum of crossing-edge charges is sufficient.
No independence from the dual prices is needed for this step. -/
theorem weighted_capacity {p : Finset (Fin n) → ℝ} {O : Finset (Fin n)}
    (hp : CutPacking c O p) (b : Sym2 (Fin n) → ℝ) (hb : ∀ e, 0 ≤ b e)
    {g : Finset (Fin n) → ℝ}
    (hg : ∀ S, p S ≠ 0 → g S ≤ ∑ e ∈ edgeFinset n, if e ∈ cutEdges S then b e else 0) :
    (∑ S, p S * g S) ≤ ∑ e ∈ edgeFinset n, c e * b e := by
  calc
    _ ≤ ∑ S, p S * ∑ e ∈ edgeFinset n, if e ∈ cutEdges S then b e else 0 := by
      refine sum_le_sum fun S _ => ?_
      by_cases hz : p S = 0
      · rw [hz, zero_mul, zero_mul]
      exact mul_le_mul_of_nonneg_left (hg S hz) (hp.nonneg S)
    _ ≤ _ := by
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_le_sum fun e he => ?_
      simpa only [sum_mul, ite_mul, mul_ite, zero_mul, mul_zero] using
        mul_le_mul_of_nonneg_right (hp.capacity e he) (hb e)

/-- The five tests are residual, zero, farthest at f, farthest at g,
and neither farthest. -/
def amp (i : Fin 5) : ℝ :=
  if i = 0 then 0.017 + 1.5*0.00025 else 1+0.003

def rate (i : Fin 5) : ℝ :=
  if i = 0 then (0.017+3*0.00025) + (0.017+0.003)/2
  else if i = 1 then 0.00025
  else if i = 2 then 0.115*(0.003+3*0.00025)
  else if i = 3 then 0.115*(0.003+3*0.00025)
  else 4*0.00025

/-- The farthest-at-f test is allowed a higher rate on an unmarked edge. -/
def extra (i : Fin 5) : ℝ := if i = 2 then 0.115*(0.017-0.003) else 0

def unitRate (i : Fin 5) : ℝ := beta * amp i * rate i
def extraRate (i : Fin 5) : ℝ := beta * amp i * extra i

def eventCost (event : Fin 5 → Labels n → Sym2 (Fin n) → Labels n → ℝ)
    (R : Labels n) (e : Sym2 (Fin n)) (T : Labels n) : ℝ :=
  if e ∈ R then ∑ i, beta * amp i * event i R e T else 0

theorem amp_nn (i : Fin 5) : 0 ≤ amp i := by unfold amp; split <;> norm_num

theorem eventCost_nn (event : Fin 5 → Labels n → Sym2 (Fin n) → Labels n → ℝ)
    (hnn : ∀ i R e T, 0 ≤ event i R e T)
    (R : Labels n) (e : Sym2 (Fin n)) (T : Labels n) : 0 ≤ eventCost event R e T := by
  exact ite_nonneg (sum_nonneg fun i _ => mul_nonneg
    (mul_nonneg beta_pos.le (amp_nn i)) (hnn i R e T)) le_rfl

end Retention
open Retention

/-- Local input to the nonterminal argument. The pointwise inequalities
need only hold where the price is nonzero. Retention can be taken to be
certain when the clean nonterminal charge vanishes identically on S. -/
structure ReferenceTests (μ : TreeDist n y) (ν : TreeDist n r) (B : Bundles c x)
    (p other : Labels n → Finset (Fin n) → ℝ) where
  unclean : Labels n → Sym2 (Fin n) → ℝ
  clean : Labels n → Finset (Fin n) → ℝ
  keep : Finset (Fin n) → Labels n → Bool
  /-- A test weight can average over auxiliary coins conditional on T. -/
  event : Fin 5 → Labels n → Sym2 (Fin n) → Labels n → ℝ
  event_nn : ∀ i R e T, 0 ≤ event i R e T
  dominated : ∀ e ∈ edgeFinset n, r e ≤ x e
  unclean_nn : ∀ T e, 0 ≤ unclean T e
  clean_nn : ∀ T S, 0 ≤ clean T S
  split : ∀ T, μ.prob T ≠ 0 → ∀ S, p T S ≠ 0 →
    other T S - clean T S ≤
      ∑ e ∈ edgeFinset n, if e ∈ cutEdges S then unclean T e else 0
  failure : ∀ e ∈ edgeFinset n, μ.expect (fun T => unclean T e) ≤
    0.115 * (0.017+0.003+0.00025) / 2 * beta * x e
  retention : ∀ S, 0.968 ≤ ν.probEvent (fun R => keep S R)
  witnesses : ∀ R, ν.prob R ≠ 0 → ∀ T, μ.prob T ≠ 0 → ∀ S, p T S ≠ 0 → keep S R →
    clean T S ≤ ∑ e ∈ edgeFinset n, if e ∈ cutEdges S then eventCost event R e T else 0
  localRate : ∀ R, ν.prob R ≠ 0 → ∀ e ∈ edgeFinset n, e ∈ R → ∀ i,
    μ.expect (event i R e) ≤
      rate i + (if e ∉ B.marked then extra i else 0)

namespace ReferenceTests
variable {μ : TreeDist n y} {ν : TreeDist n r} {B : Bundles c x}
    {p other : Labels n → Finset (Fin n) → ℝ}
    (d : ReferenceTests μ ν B p other)

/-- A clean multiplier retained by R. -/
def kept (T R : Labels n) : ℝ :=
  ∑ S, p T S * (if d.keep S R then d.clean T S else 0)

/-- Independence of R allows a lower bound on the retained part for each
fixed T, even for sample-dependent dual prices. -/
theorem retained_lower (T : Labels n) (hp : CutPacking c (oddVerts T) (p T)) :
    0.968 * (∑ S, p T S * d.clean T S) ≤ ν.expect (d.kept T) := by
  unfold kept
  rw [avg_sum ν univ (fun S R => p T S * (if d.keep S R then d.clean T S else 0)), mul_sum]
  refine sum_le_sum fun S _ => ?_
  rw [ν.expect_mul_left, avg_indicator ν (fun R => d.keep S R = true), mul_comm (0.968 : ℝ), mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (d.retention S) (d.clean_nn T S))
    (hp.nonneg S)

/-- Four nearest/farthest tests and the residual are each paid at most
once per edge, no matter how many cuts have the same witness. -/
theorem retained_upper {T R : Labels n} (hR : ν.prob R ≠ 0) (hT : μ.prob T ≠ 0)
    (hp : CutPacking c (oddVerts T) (p T)) :
    d.kept T R ≤ ∑ e ∈ edgeFinset n, c e * eventCost d.event R e T := by
  refine weighted_capacity hp (fun e => eventCost d.event R e T)
    (fun e => eventCost_nn _ d.event_nn _ _ _) ?_
  intro S hS
  split
  · exact d.witnesses R hR T hT S hS ‹_›
  · exact sum_nonneg fun e _ => ite_nonneg (eventCost_nn _ d.event_nn _ _ _) le_rfl

/-- Contribution of the unclean discounts. -/
theorem failure_le (hc : IsMetric c)
    (hp : ∀ T, μ.prob T ≠ 0 → CutPacking c (oddVerts T) (p T)) :
    μ.expect (fun T => ∑ S, p T S * other T S) -
    μ.expect (fun T => ∑ S, p T S * d.clean T S) ≤
    0.115*(0.017+0.003+0.00025)/2*beta*lpCost c x := by
  have h := avg_mono μ (fun T hT => weighted_capacity (hp T hT) (d.unclean T)
    (d.unclean_nn T) (g := fun S => other T S - d.clean T S) (d.split T hT))
  rw [μ.expect_sum _ (fun e T => c e*d.unclean T e)] at h
  simp only [TreeDist.expect, mul_sub, sum_sub_distrib] at h ⊢
  refine h.trans ?_
  rw [lpCost, mul_sum]
  refine sum_le_sum fun e he => ?_
  have hlim := mul_le_mul_of_nonneg_left (d.failure e he) (hc.nonneg e)
  rw [← μ.expect_mul_left] at hlim
  exact hlim.trans_eq (by ring)

/-- Per-edge estimate conditional on the independent reference tree. -/
theorem local_cost_le {R : Labels n} (hR : ν.prob R ≠ 0)
    {e : Sym2 (Fin n)} (he : e ∈ edgeFinset n) :
    μ.expect (eventCost d.event R e) ≤
    if e ∈ R then (∑ i, unitRate i) + (if e ∉ B.marked then ∑ i, extraRate i else 0) else 0 := by
  unfold eventCost
  by_cases her : e ∈ R
  · simp only [ite_eq_left her]
    rw [avg_sum μ univ (fun i T => beta * amp i * d.event i R e T)]
    have heq : (if e ∉ B.marked then ∑ i, extraRate i else 0) =
        ∑ i, if e ∉ B.marked then extraRate i else 0 := by
      by_cases h : e ∈ B.marked <;> simp [h]
    rw [heq, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [μ.expect_mul_left]
    have h := mul_le_mul_of_nonneg_left (d.localRate R hR e he her i)
      (mul_nonneg beta_pos.le (amp_nn i))
    simpa only [unitRate, extraRate, mul_add, mul_ite, mul_zero] using h
  · simp [her, μ.expect_const]

/-- Average over both independent trees. The reference marginal appears
because the local test is charged only on the event e ∈ R. -/
theorem two_tree_cost_le {e : Sym2 (Fin n)} (he : e ∈ edgeFinset n) :
    ν.expect (fun R => μ.expect (eventCost d.event R e)) ≤
      x e * ((∑ i, unitRate i) + (if e ∉ B.marked then ∑ i, extraRate i else 0)) := by
  have h := avg_mono ν (fun _ hR => d.local_cost_le hR he)
  refine h.trans ?_
  rw [TreeDist.expect]
  simp only [mul_ite, mul_zero, ← sum_filter, ← sum_mul, ν.marginals e he]
  apply mul_le_mul_of_nonneg_right (d.dominated e he)
  split <;> norm_num [Fin.sum_univ_succ, unitRate, extraRate, rate, extra, amp, beta]

/-- Pure accounting: unmarked edges carry the one additional rate. -/
private theorem rates_sum (B : Bundles c x) :
    (∑ e ∈ edgeFinset n,
      c e * (x e * ((∑ i, unitRate i) + (if e ∉ B.marked then ∑ i, extraRate i else 0)))) =
    (∑ i, unitRate i) * lpCost c x + (∑ i, extraRate i) * B.outside := by
  rw [B.outside_eq, lpCost, mul_sum, mul_sum, ← filter_notMem_eq_sdiff, sum_filter,
    ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  by_cases he : e ∈ B.marked <;> simp [he] <;> ring

theorem clean_le (hc : IsMetric c)
    (hp : ∀ T, μ.prob T ≠ 0 → CutPacking c (oddVerts T) (p T)) :
    0.968 * μ.expect (fun T => ∑ S, p T S * d.clean T S) ≤
      (∑ i, unitRate i) * lpCost c x + (∑ i, extraRate i) * B.outside := by
  rw [← μ.expect_mul_left, ← rates_sum B]
  have hlo := avg_mono μ (fun T hT => d.retained_lower T (hp T hT))
  rw [avg_swap μ ν d.kept] at hlo
  refine hlo.trans ?_
  have hu := avg_mono ν (fun R hR =>
    avg_mono μ (fun T hT => d.retained_upper hR hT (hp T hT)))
  refine hu.trans ?_
  simp_rw [μ.expect_sum _ (fun e T => c e * eventCost d.event _ e T), μ.expect_mul_left]
  rw [ν.expect_sum _ (fun e R => c e * μ.expect (eventCost d.event R e))]
  refine sum_le_sum fun e he => ?_
  rw [ν.expect_mul_left]
  exact mul_le_mul_of_nonneg_left (d.two_tree_cost_le he) (hc.nonneg e)

include d in
/-- Derive the complete nonterminal budget from the local tests, cut
capacities, and the independent reference law. -/
theorem aggregate (hc : IsMetric c)
    (hp : ∀ T, μ.prob T ≠ 0 → CutPacking c (oddVerts T) (p T)) :
    Charges.NonterminalTests (lpCost c x) B.outside beta
      (μ.expect fun T => ∑ S, p T S * other T S) := by
  let N := μ.expect fun T => ∑ S, p T S * d.clean T S
  let L := lpCost c x
  let U := μ.expect fun T => ∑ S, p T S * other T S
  refine ⟨U - N, unitRate 0 * L, unitRate 1 * L,
    unitRate 2 * L + extraRate 2 * B.outside, unitRate 3 * L, unitRate 4 * L,
    ?_, d.failure_le hc hp, ?_, ?_, ?_, ?_, ?_⟩
  · change 0.968 * (U - (U - N)) ≤ _
    rw [sub_sub_cancel]
    have h := d.clean_le hc hp
    change 0.968 * N ≤ _ * L + _ at h
    norm_num [Fin.sum_univ_succ, unitRate, extraRate, rate, extra, amp] at h ⊢
    linarith only [h]
  all_goals
    dsimp [L]
    norm_num [unitRate, extraRate, rate, extra, amp] ; exact le_of_eq (by ring)

end ReferenceTests
end RecursiveTSP
