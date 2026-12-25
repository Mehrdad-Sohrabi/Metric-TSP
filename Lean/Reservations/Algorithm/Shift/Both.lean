import Shift.BothTrials
import Shift.Joint

/-!
# Both joint comparisons for one deterministic polynomial-time tour

One run builds the entire list and its nonnegative-gain subsequence,
then compares both repaired tours and the baseline in original prices.
The decision in Grid.score_target therefore applies to this output.
-/
namespace Reservations.ShiftMachine
open MetricTSP Turing Turing.MultiTapeTM

variable {n : ℕ} {c : Prices n} {xs : List ℚ}
  {d : Bands (realCost c) (edgeVec n xs)} {hx : IsHeldKarpFeasible (edgeVec n xs)}
  {K : Prim.Links n} {b : Bundle} {ts : Price.Trials}

def ScoreTest (hn : 3 ≤ n) (hc : Metric c)
    (hu : TSPGap.lpCost (realCost c) (edgeVec n xs) = 1)
    (hK : TSPGap.IsKruskal (-(realCost c)) K) (v : Built d hx b) :=
  let g := Grid.metricData hn (metric_gap hc) (Near.feasible_gap hx) hu hK
  (Column.margin:ℝ) + g.D d.u ≤ Grid.totalScore v.Q (metric_gap hc) (g.H d.u)

lemma score_target (hn : 3 ≤ n) (hc : Metric c)
    (hu : TSPGap.lpCost (realCost c) (edgeVec n xs) = 1)
    (hK : TSPGap.IsKruskal (-(realCost c)) K) (v : Built d hx b)
    {L y : ℝ} (hl : 0 ≤ L) (h : y ≤ (positiveLimit hn hc hu hK v + 1/2)*L)
    (test : ScoreTest hn hc hu hK v) : Bound y L := by
  apply to_target hl
  refine h.trans (mul_le_mul_of_nonneg_right ?_ hl)
  dsimp only [positiveLimit,margin]
  dsimp only [ScoreTest] at test
  have he : (Column.margin:ℝ) = 4350669 / 43317200000 := by
    norm_num [Column.margin,Column.lower,Column.upper]
  linarith only [test,he]

def JointBound (hn : 3 ≤ n) (c : Prices n) (xs : List ℚ)
    (hx : IsHeldKarpFeasible (edgeVec n xs)) (result : Construction) (y : ℝ) : Prop :=
  let out := result.1
  let L := TSPGap.lpCost (realCost c) (edgeVec n xs)
  if out.1 then L = 0 ∧ y ≤ 0 else
    ∃ z : ℚ, 0 < z ∧ (z:ℝ) = L ∧ out.2.2.1 = input (divided c z) ∧
      ∃ hd : Metric (divided c z),
      ∃ hu : TSPGap.lpCost (realCost (divided c z)) (edgeVec n xs) = 1,
      ∃ K, Prim.Optimal c out.2.2.2.1 K ∧
      ∃ hK : TSPGap.IsKruskal (-(realCost (divided c z))) K,
      ∃ ok : Qualifies hn hd hx hu hK out.2.2.2.2,
      let g := Bands.fromShift (realCost (divided c z)) (edgeVec n xs) out.2.2.2.2 ok.1
      let second := positiveBundle ((input (divided c z),out.2.2.2.2),xs) result.2.1
      ∃ v : Built g hx result.2, ∃ w : Built g hx second,
        (∀ R, (v.P.localPlan R).Full) ∧ Replays v.P (positives v.P) w.P ∧
        y ≤ (pairLimit hn hd hu hK v + 1/2)*L ∧
        y ≤ (jointLimit hn hd hu hK v + 1/2)*L ∧
        y ≤ (positiveLimit hn hd hu hK v + 1/2)*L ∧
        (ScoreTest hn hd hu hK v → Bound y L)

structure JointComparison (hn : 3 ≤ n) (c : Prices n) (xs : List ℚ)
    (hx : IsHeldKarpFeasible (edgeVec n xs)) (t : List ℕ) : Prop
    extends FullComparison hn c xs hx t where
  joint : JointBound hn c xs hx (constructForest (input c,xs)) (cycleCost c tour)

attribute [local irreducible] constructForest positiveBundle

theorem both_trials (hn : 3 ≤ n) (hc : Metric c)
    (hl : xs.length = (edgePairs n).length) (hx : IsHeldKarpFeasible (edgeVec n xs))
    (ha : fullCandidate (input c,xs) ∈ ts)
    (hb : shortTrial xs (constructForest (input c,xs)) ∈ ts) :
    JointComparison hn c xs hx (Price.select (input c,ts)) := by
  have h := compare_trials hn hc hl hx ha
  refine ⟨h,?_⟩
  have hp := h.pairs
  dsimp only [PairBound] at hp
  dsimp only [JointBound]
  split at hp <;> rename_i he
  · rw [ite_eq_left he]
    exact hp
  · rw [ite_eq_right he]
    obtain ⟨z,hz,hz',hm,hd,hu,K,htree,hK,ok,v,hf,hfull,_⟩ := hp
    dsimp only [fullCandidate,firstTrial] at ha
    dsimp only [shortTrial] at hb
    rw [hm] at ha hb
    have hinput : ReplayInput (divided c z) xs := ⟨by omega,hd,hl,hx⟩
    obtain ⟨w,hw⟩ := positiveBundle_spec hinput (s := (constructForest (input c,xs)).1.2.2.2.2)
      rfl v.records
    obtain ⟨_,⟨t⟩⟩ := decode_tests hd v
    obtain ⟨_,⟨t'⟩⟩ := decode_tests hd w
    have hj := scaled_expense hn hc hz hz' v t ha h.tour (t.joint hn hd hu hK)
    have hpos := scaled_expense hn hc hz hz' w t' hb h.tour (t'.positive hn hd hu hK hw)
    exact ⟨z,hz,hz',hm,hd,hu,K,htree,hK,ok,v,w,hf,hw,hfull,hj,hpos,
      score_target hn hd hu hK v (hz' ▸ (Rat.cast_pos.mpr hz).le) hpos⟩

theorem bothSolve_machine :
    Machine suppliedEncoding natEncoding bothSolve ∧
    ∀ {k : ℕ} (hn : 3 ≤ k) (d : Prices k), Metric d → ∀ ys : List ℚ,
      ys.length = (edgePairs k).length → ∀ hx : IsHeldKarpFeasible (edgeVec k ys),
      JointComparison hn d ys hx (bothSolve (input d,ys)) := by
  refine ⟨compile bothSolve_poly,?_⟩
  intro k hn d hd ys hl hy
  exact both_trials hn hd hl hy (ts := bothTrials (input d,ys))
    (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_singleton_self _))

theorem bothCosts_machine :
    Machine matrixEncoding natEncoding bothCosts ∧
    ∀ {k : ℕ} (hn : 3 ≤ k) (d : Prices k), Metric d →
      let ys := lpVector (input d)
      ∃ ho : IsHeldKarpOptimal (realCost d) (edgeVec k ys),
        JointComparison hn d ys ho.1 (bothCosts (input d)) := by
  refine ⟨compile bothCosts_poly,?_⟩
  intro k hn d hd
  obtain ⟨hl,ho⟩ := lp_machine.2 hn d hd
  exact ⟨ho,bothSolve_machine.2 hn d hd _ hl ho.1⟩

end Reservations.ShiftMachine
