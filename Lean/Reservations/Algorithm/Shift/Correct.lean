import Shift.SelectTime

/-! # Deterministic selection on every normalized rational instance -/

namespace Reservations.ShiftMachine
open MetricTSP Turing Turing.MultiTapeTM

variable {n : ℕ} {c : Prices n} {xs : List ℚ}

def Qualifies (hn : 3 ≤ n) (hc : Metric c)
    (hx : IsHeldKarpFeasible (edgeVec n xs))
    (hu : TSPGap.lpCost (realCost c) (edgeVec n xs) = 1)
    {T : Prim.Links n} (ht : TSPGap.IsKruskal (-(realCost c)) T) (s : ℚ) : Prop :=
  let d := Grid.metricData hn (metric_gap hc) (Near.feasible_gap hx) hu ht
  (s:ℝ) ∈ Set.Ioo (1:ℝ) (Column.mu:ℝ) ∧
    (s:ℝ) ∉ Finset.univ.image d.a ∧
    gridObjective d.H d.D d.residual s < shiftLimit (1 - ∑ e ∈ T, realCost c e)

/-- The rows and the chosen shift do not depend on a choice of a tied minimum tree. -/
theorem shift_correct (hn : 3 ≤ n) (hc : Metric c)
    (hl : xs.length = (edgePairs n).length) (hx : IsHeldKarpFeasible (edgeVec n xs))
    (hu : TSPGap.lpCost (realCost c) (edgeVec n xs) = 1)
    {T : Prim.Links n} (ht : TSPGap.IsKruskal (-(realCost c)) T) :
    Qualifies hn hc hx hu ht (shift (input c,xs)) := by
  have h := rows_match hn hc hl hx hu ht
  exact (h.good_iff _).mp (select_good _ h.exists_good)

def chooseWithTree (p : Raw) := (Prim.rationalTree p.1,shift p)

theorem chooseWithTree_poly :
    ComputableInPolyTime chooseWithTree suppliedEncoding (encPair edgesEncoding encRat) :=
  ((Prim.tree_poly.comp normalize_poly).comp
    (ComputableInPolyTime.fst matrixEncoding vectorEncoding)).prod shift_poly

theorem shift_machine :
    Machine suppliedEncoding (encPair edgesEncoding encRat) chooseWithTree ∧
    ∀ {k : ℕ} (hn : 3 ≤ k) (d : Prices k) (hd : Metric d) (ys : List ℚ),
      ys.length = (edgePairs k).length → ∀ hx : IsHeldKarpFeasible (edgeVec k ys),
      ∀ hu : TSPGap.lpCost (realCost d) (edgeVec k ys) = 1,
      let out := chooseWithTree (input d,ys)
      ∃ T, Prim.Optimal d out.1 T ∧ ∃ ht : TSPGap.IsKruskal (-(realCost d)) T,
        Qualifies hn hd hx hu ht out.2 := by
  refine ⟨compile chooseWithTree_poly,?_⟩
  intro k hn d hd ys hl hx hu
  obtain ⟨T,hT,hk,_⟩ := Prim.rationalTree_grid (by omega : 1 ≤ k) hd
  exact ⟨T,hT,hk,shift_correct hn hd hl hx hu hk⟩

end Reservations.ShiftMachine
