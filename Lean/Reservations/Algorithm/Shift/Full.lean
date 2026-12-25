import Shift.Candidate

/-!
# A deterministic implementation of the full-list tour comparison

The output is a concrete Hamiltonian tour. The original-price comparison
is simultaneous with the Christofides bound, and the stronger decimal
follows whenever either comparison reaches the target.
-/
namespace Reservations.ShiftMachine
open MetricTSP Turing Turing.MultiTapeTM

variable {n : ℕ} {c : Prices n} {xs : List ℚ} {ts : Price.Trials}

/-- The bound in Section 3. All data are read from the computed output.
At positive cost the same rational shift satisfies the analytic comparison. -/
def PairBound (hn : 3 ≤ n) (c : Prices n) (xs : List ℚ)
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
      ∃ v : Built (Bands.fromShift (realCost (divided c z)) (edgeVec n xs)
        out.2.2.2.2 ok.1) hx result.2,
        (∀ R, (v.P.localPlan R).Full) ∧
        y ≤ (pairLimit hn hd hu hK v + 1/2)*L ∧
        (pairLimit hn hd hu hK v ≤ 1 - 4350669 / 43317200000 → Bound y L)

structure FullComparison (hn : 3 ≤ n) (c : Prices n) (xs : List ℚ)
    (hx : IsHeldKarpFeasible (edgeVec n xs)) (t : List ℕ) : Prop where
  tour : IsTour n t
  baseline : cycleCost c tour ≤ (3/2 - 1/(n:ℝ))*TSPGap.lpCost (realCost c) (edgeVec n xs)
  easy : (Christofides.CheapTree c (edgeVec n xs)) →
    Bound (cycleCost c tour) (TSPGap.lpCost (realCost c) (edgeVec n xs))
  pairs : PairBound hn c xs hx (constructForest (input c,xs)) (cycleCost c tour)

theorem compare_trials (hn : 3 ≤ n) (hc : Metric c)
    (hl : xs.length = (edgePairs n).length) (hx : IsHeldKarpFeasible (edgeVec n xs))
    (hin : fullCandidate (input c,xs) ∈ ts) :
    FullComparison hn c xs hx (Price.select (input c,ts)) := by
  obtain ⟨ht,hbase,heasy⟩ := Price.batch_machine.2 hn c hc _ (Near.feasible_gap hx) ts
  refine ⟨ht,hbase,fun h => heasy (.inl h),?_⟩
  have h := constructForest_spec hn hc hl hx
  unfold fullCandidate firstTrial at hin
  dsimp only [PairBound]
  dsimp only [Constructed] at h
  split at h <;> rename_i he
  · rw [ite_eq_left he]
    rw [h.1,mul_zero] at hbase
    exact ⟨h.1,hbase⟩
  · rw [ite_eq_right he]
    obtain ⟨z,hz,hz',hm,hd,hu,K,htree,hK,ok,v,hfull⟩ := h
    rw [hm] at hin
    have hb := proposal_bound hn hc hz hz' hd hu hK v hin ht
    refine ⟨z,hz,hz',hm,hd,hu,K,htree,hK,ok,v,hfull,hb,?_⟩
    intro hh
    have hpos : 0 ≤ TSPGap.lpCost (realCost c) (edgeVec n xs) := hz' ▸ (Rat.cast_pos.mpr hz).le
    apply to_target hpos
    exact hb.trans (mul_le_mul_of_nonneg_right (by unfold margin; linarith only [hh]) hpos)

theorem pairSolve_machine :
    Machine suppliedEncoding natEncoding pairSolve ∧
    ∀ {k : ℕ} (hn : 3 ≤ k) (d : Prices k), Metric d → ∀ ys : List ℚ,
      ys.length = (edgePairs k).length → ∀ hx : IsHeldKarpFeasible (edgeVec k ys),
      FullComparison hn d ys hx (pairSolve (input d,ys)) :=
  ⟨compile pairSolve_poly,fun hn _ hd _ hl hx =>
    compare_trials hn hd hl hx (List.mem_singleton_self _)⟩

theorem pairCosts_machine :
    Machine matrixEncoding natEncoding pairCosts ∧
    ∀ {k : ℕ} (hn : 3 ≤ k) (d : Prices k), Metric d →
      let ys := lpVector (input d)
      ∃ ho : IsHeldKarpOptimal (realCost d) (edgeVec k ys),
        FullComparison hn d ys ho.1 (pairCosts (input d)) := by
  refine ⟨compile pairCosts_poly,?_⟩
  intro k hn d hd
  obtain ⟨hl,ho⟩ := lp_machine.2 hn d hd
  exact ⟨ho,pairSolve_machine.2 hn d hd _ hl ho.1⟩

end Reservations.ShiftMachine
