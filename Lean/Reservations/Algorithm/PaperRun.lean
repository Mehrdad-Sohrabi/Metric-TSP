import PaperRetention
import PaperInput
import Shift.Both

/-!
# From the rational input to a common grid, pair tours and retention thresholds

The input is the supplied metric and supplied feasible LP point. The same
computed shift and normalized costs determine the full record of pair
removals and the cells tested by the §8 sweep. Its order is immaterial.
On zero LP cost the tour already costs zero and the sweep is skipped.
This is the corresponding part of the algorithm in Theorem 1.1.
-/
namespace Reservations.Paper
open MetricTSP Turing Turing.MultiTapeTM ShiftMachine
set_option maxHeartbeats 2400000

abbrev RunRecord := ShiftMachine.Construction × List ℚ × List ℕ
abbrev recordEnc := encPair constructionEnc (encPair vectorEncoding natEncoding)

def run (p : Raw) : RunRecord :=
  let t := constructForest p
  let qs := if t.1.1 then [] else sweep ((t.1.2.2.1,t.1.2.2.2.2),p.2)
  (t,qs,bothSolve p)

section
open ComputableInPolyTime
attribute [local irreducible] encUnary encNat encRat encList encPair constructForest sweep bothSolve

theorem run_poly : ComputableInPolyTime run suppliedEncoding recordEnc := by
  have ho := constructForest_poly.fst'.snd'.snd'
  have hp := (ho.fst'.prod ho.snd'.snd').prod (snd matrixEncoding vectorEncoding)
  have hs := ComputableInPolyTime.ite constructForest_poly.fst'.fst' (const []) (sweep_poly.comp hp)
  exact constructForest_poly.prod (hs.prod bothSolve_poly)
end

open Finset
variable {n : ℕ} {c : Prices n} {xs : List ℚ}

def Covers (d : Bands (realCost c) (edgeVec n xs)) (M : List ℚ) : Prop :=
  M.Nodup ∧ (∀ t ∈ M, (t:ℝ) ∈ Set.Ioo (0:ℝ) 1) ∧
  ∀ z ∈ Set.Ico (0:ℝ) 1, ∃ m ∈ M, ∀ r : Fin n, ∀ U ∈ d.nodes,
    Laminar.initKeep (edgeVec n xs) r (Retention.eta z) U ↔
    Laminar.initKeep (edgeVec n xs) r (Retention.eta m) U

theorem covers_sweep (hn : 3 ≤ n) (hc : Metric c)
    (hl : xs.length = (edgePairs n).length) (hx : IsHeldKarpFeasible (edgeVec n xs))
    {d : Bands (realCost c) (edgeVec n xs)} {s : ℚ} (hs : (s:ℝ) = d.u) :
    Covers d (sweep ((input c,s),xs)) := by
  refine ⟨(unique_spec _).1,fun _ hm => (regular_interval hm).1,?_⟩
  intro z hz
  obtain ⟨m,hm,_,he⟩ := represented (by omega) hc hl hx hs hz
  exact ⟨m,hm,he⟩

def PreparedSweep (hn : 3 ≤ n) (c : Prices n) (xs : List ℚ)
    (hx : IsHeldKarpFeasible (edgeVec n xs)) (t : RunRecord) : Prop :=
  let out := t.1.1
  if out.1 then
    TSPGap.lpCost (realCost c) (edgeVec n xs) = 0 ∧ t.2.1 = []
  else
    ∃ z : ℚ, 0 < z ∧ (z : ℝ) = TSPGap.lpCost (realCost c) (edgeVec n xs) ∧
      out.2.2.1 = input (divided c z) ∧
      ∃ hd : Metric (divided c z),
      ∃ hu : TSPGap.lpCost (realCost (divided c z)) (edgeVec n xs) = 1,
      ∃ T, Prim.Optimal c out.2.2.2.1 T ∧
      ∃ ht : TSPGap.IsKruskal (-(realCost (divided c z))) T,
      ∃ ok : Qualifies hn hd hx hu ht out.2.2.2.2,
        let g := Bands.fromShift (realCost (divided c z)) (edgeVec n xs) out.2.2.2.2 ok.1
        Exhaustive g hx t.1.2 ∧ Covers g t.2.1

attribute [local irreducible] constructForest bothSolve

theorem prepare (hn : 3 ≤ n) (hc : Metric c)
    (hl : xs.length = (edgePairs n).length) (hx : IsHeldKarpFeasible (edgeVec n xs)) :
    PreparedSweep hn c xs hx (run (input c,xs)) := by
  have h := constructForest_spec hn hc hl hx
  dsimp only [PreparedSweep,run]
  dsimp only [Constructed] at h
  split at h <;> rename_i he
  · simp only [ite_eq_left he]
    exact ⟨h.1,trivial⟩
  rw [ite_eq_right he]
  obtain ⟨z,hz,hz',hm,hd,hu,T,hT,ht,ok,hf⟩ := h
  refine ⟨z,hz,hz',hm,hd,hu,T,hT,ht,ok,hf,?_⟩
  rw [ite_eq_right he,hm]
  exact covers_sweep hn hd hl hx rfl

/-- A single polynomial time program on the two rational input matrices.
The output contains the complete full-list construction, all thresholds
and a tour witnessing both full-list and skipped-list comparisons. -/
theorem common_machine :
    Machine suppliedEncoding recordEnc run ∧
    ∀ {k : ℕ} (hn : 3 ≤ k) (d : Prices k), Metric d → ∀ ys : List ℚ,
    ys.length = (edgePairs k).length → ∀ hx : IsHeldKarpFeasible (edgeVec k ys),
      let t := run (input d,ys)
      PreparedSweep hn d ys hx t ∧ JointComparison hn d ys hx t.2.2 := by
  refine ⟨compile run_poly,?_⟩
  intro k hn d hd ys hl hx
  exact ⟨prepare hn hd hl hx,bothSolve_machine.2 hn d hd ys hl hx⟩

theorem common_matrices :
    (∃ cert : TM2ComputableInPolyTime suppliedEncoding recordEnc run,
      ∀ s, Finite (cert.tm.Γ s)) ∧
    ∀ {k : ℕ} (hn : 3 ≤ k) (d x : Fin k → Fin k → ℚ)
      (cs : ∀ i j, d i j = d j i) (_ : ∀ i j, 0 ≤ d i j)
      (_ : ∀ i, d i i = 0) (_ : ∀ i j l, d i l ≤ d i j + d j l)
      (_ : ∀ i j, x i j = x j i) (_ : ∀ i j, 0 ≤ x i j) (_ : ∀ i, x i i = 0)
      (_ : ∀ i, ∑ j, x i j = 2)
      (_ : ∀ S : Finset (Fin k), S.Nonempty → S ≠ univ → 2 ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, x i j),
      let t := run (matrixInput d x)
      let C : Prices k := Sym2.lift ⟨d,cs⟩
      ∃ hx : IsHeldKarpFeasible (edgeVec k (lpEntries x)),
        PreparedSweep hn C (lpEntries x) hx t ∧ JointComparison hn C (lpEntries x) hx t.2.2 := by
  refine ⟨common_machine.1,?_⟩
  intro k hn d x cs cn cd ct xs xn xd deg cuts
  let C : Prices k := Sym2.lift ⟨d,cs⟩
  have hd : Metric C := Poly.matrix_metric cs cn cd ct
  have hx := feasible_entries x xs xn xd deg cuts
  exact ⟨hx,common_machine.2 hn C hd _ (entries_length x) hx⟩

end Reservations.Paper

#print axioms Reservations.Paper.common_machine
#print axioms Reservations.Paper.common_matrices
