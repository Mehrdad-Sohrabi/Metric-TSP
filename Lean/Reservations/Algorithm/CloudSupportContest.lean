import CloudSupportMachine
import PaperLedger

/-!
# Pricing the actual output before the decimal comparison

On a positive, fully supported supplied point, the algorithm needs the
coefficient `uniform`. The earlier decimal bound alone would not pay for
the perturbation. The cheap-tree and score cases are recovered directly
from the selection comparisons. For the remaining cases a continuation
may give a direct cost comparison or the former final ledger.
-/
namespace Reservations.Paper.Spread
open MetricTSP Turing Turing.MultiTapeTM ShiftMachine Finset
set_option maxHeartbeats 3200000
set_option maxRecDepth 9000

def solvePoint (more : More) (p : Raw) : List ℕ := Spread.run (answer more) p

theorem solvePoint_poly {more : More} (time : ComputableInPolyTime more batchEncoding toursEncoding) :
    ComputableInPolyTime (solvePoint more) suppliedEncoding natEncoding :=
  run_poly (answer_poly time)

variable {n : ℕ} {c : Prices n} {xs : List ℚ}

theorem solvePoint_positive (more : More) (hn : 3 ≤ n) (hc : Metric c)
    (hl : xs.length = (edgePairs n).length)
    (hp : 0 < TSPGap.lpCost (realCost c) (edgeVec n xs)) :
    solvePoint more (input c,xs) = answer more (prepared (input c,xs)) :=
  run_positive _ hn hc hl hp

noncomputable section

/-- The residual hypothesis concerns only nonloop-positive arrays. -/
def Outstanding (more : More) : Prop :=
  ∀ {k : ℕ} (hn : 3 ≤ k) (d : Prices k), Metric d → ∀ a : List ℚ,
    a.length = (edgePairs k).length → ∀ hx : IsHeldKarpFeasible (edgeVec k a),
    (∀ e, ¬ e.IsDiag → 0 < edgeVec k a e) →
    let p := (input d,a)
    let L := TSPGap.lpCost (realCost d) (edgeVec k a)
    let result := constructForest p
    let shiftValue := result.1.2.2.2.2
    StageSpec hn ⟨0,by omega⟩ d a hx (stages 0 p) →
    ¬ Christofides.CheapTree d (edgeVec k a) →
    ∀ (z : ℚ), 0 < z → (z:ℝ) = L → result.1.2.2.1 = input (divided d z) →
    ∀ (hd : Metric (divided d z))
      (hu : TSPGap.lpCost (realCost (divided d z)) (edgeVec k a) = 1)
      (K : Prim.Links k), Prim.Optimal d result.1.2.2.2.1 K →
    ∀ (hK : TSPGap.IsKruskal (-(realCost (divided d z))) K)
      (ok : Qualifies hn hd hx hu hK shiftValue),
    let g := Grid.metricData hn (metric_gap hd) (Near.feasible_gap hx) hu hK
    let D := Bands.fromShift (realCost (divided d z)) (edgeVec k a) shiftValue ok.1
    ∀ (v : Built D hx result.2), (∀ R, (v.P.localPlan R).Full) →
    ¬ ScoreTest hn hd hu hK v →
    ∀ (y : ℝ), y ≤ (jointLimit hn hd hu hK v + 1/2)*L →
      y ≤ (positiveLimit hn hd hu hK v + 1/2)*L →
      (∀ t ∈ more (batch p), ∀ ht : IsTour k t, y ≤ cycleCost d ht) →
      y ≤ uniform * L ∨
        FinalRows (3/2 - y/L) (g.H shiftValue) (g.D shiftValue) (g.residual shiftValue)

theorem precise_final {H D residual Δ y L : ℝ} (hp : 0 < L)
    (hs : (Column.Q:ℝ)*H + (Column.P:ℝ)*D - residual <
      (Column.Hrho:ℝ)*((Column.Q:ℝ)*Δ + (Column.P:ℝ)*(Column.u:ℝ)^2/2))
    (hm : Δ ≤ 3/2 - y/L) (rows : FinalRows (3/2-y/L) H D residual) :
    y ≤ uniform * L := by
  obtain ⟨w,F,h,⟨raw⟩,cover⟩ := rows
  let a : Comparison (3/2-y/L) :=
    ⟨w,Column.peak,Column.peak,Column.peak,Column.peak,H,D,residual,Δ,F,_,
      le_rfl,le_rfl,le_rfl,le_rfl,h,hm,raw.bound,hs.le,Analysis.retention_bound,cover⟩
  apply (div_le_iff₀ hp).mp
  have b := a.normalized.1
  rw [sub_sub_cancel] at b
  exact b

theorem precise_cheap (hn : 3 ≤ n) (hc : Metric c)
    (hx : IsHeldKarpFeasible (edgeVec n xs)) (cheap : Christofides.CheapTree c (edgeVec n xs))
    (hb : IsTour n (bothSolve (input c,xs))) :
    cycleCost c hb ≤ uniform * TSPGap.lpCost (realCost c) (edgeVec n xs) := by
  obtain ⟨ht,h⟩ := Christofides.comparative hn hc (Near.feasible_gap hx)
  obtain ⟨_,hm⟩ := Price.select_spec hn hc (bothTrials (input c,xs))
  obtain ⟨T,hT,hle⟩ := cheap
  refine (hm _ (List.mem_cons_self ..) ht).trans ((h T hT).trans ?_)
  have num : (Column.margin:ℝ) = 4350669 / 43317200000 := by
    norm_num [Column.margin,Column.lower,Column.upper]
  rw [uniform,num]
  linarith only [hle]

theorem precise_score (hn : 3 ≤ n) (hc : Metric c)
    {K : Prim.Links n} {hx : IsHeldKarpFeasible (edgeVec n xs)}
    {d : Bands (realCost c) (edgeVec n xs)} {b : Bundle}
    (hu : TSPGap.lpCost (realCost c) (edgeVec n xs) = 1)
    (hK : TSPGap.IsKruskal (-(realCost c)) K) (v : Built d hx b)
    {L y : ℝ} (hl : 0 ≤ L) (h : y ≤ (positiveLimit hn hc hu hK v + 1/2)*L)
    (test : ScoreTest hn hc hu hK v) : y ≤ uniform * L := by
  refine h.trans (mul_le_mul_of_nonneg_right ?_ hl)
  dsimp only [positiveLimit,uniform]
  dsimp only [ScoreTest] at test
  linarith only [test]

attribute [local irreducible] bothSolve stages constructForest positiveBundle

theorem answer_uniform {more : More} (left : Outstanding more) :
    PositiveGuarantee (answer more) := by
  intro n hn c hc xs hl hx pos hp
  have hb := bothSolve_machine.2 hn c hc _ hl hx
  obtain ⟨ht,hle,hmin⟩ := cheapest more hn hc hb.tour
  refine ⟨ht,?_⟩
  by_cases cheap : Christofides.CheapTree c (edgeVec n xs)
  · exact hle.trans (precise_cheap hn hc hx cheap hb.tour)
  have ok := hb.joint
  dsimp only [JointBound] at ok
  split at ok
  · exact (hp.ne' ok.1).elim
  obtain ⟨z,hz,hL,hout,hd,hu,K,htree,hK,good,v,_,full,_,_,hj,hpos,_⟩ := ok
  by_cases enough : ScoreTest hn hd hu hK v
  · exact hle.trans (precise_score hn hd hu hK v hp.le hpos enough)
  have r := left hn c hc _ hl hx pos (stages_spec hn ⟨0,by omega⟩ hc hl hx)
    cheap z hz hL hout hd hu K htree hK good v full enough _ (hle.trans hj) (hle.trans hpos) hmin
  rcases r with direct|rows
  · exact direct
  have mst := minimum_tree_row hn hc hx hz hL hK hb.tour hle
  exact precise_final hp good.2.2 mst rows

theorem solvePoint_delivers {more : More} (left : Outstanding more)
    (hn : 3 ≤ n) (hc : Metric c) (hl : xs.length = (edgePairs n).length)
    (hx : IsHeldKarpFeasible (edgeVec n xs)) :
    Delivers c (edgeVec n xs) (solvePoint more (input c,xs)) :=
  run_delivers (answer_uniform left) hn hc hl hx

end
end Reservations.Paper.Spread
#print axioms Reservations.Paper.Spread.answer_uniform
#print axioms Reservations.Paper.Spread.solvePoint_delivers
