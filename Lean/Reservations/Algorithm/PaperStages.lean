import PaperRun
import PaperChoices

/-!
# The common shift and the initial families as a single computation

All positive-cost cases use the computed tree and the same shift. For any
fixed root index the extra output lists the initial family for each tested
threshold. Tests for special walls are subsequent decisions.
-/
namespace Reservations.Paper
open MetricTSP Turing Turing.MultiTapeTM ShiftMachine Finset Laminar
set_option maxHeartbeats 2400000

def stages (root : ℕ) (p : Raw) : RunRecord × Agenda :=
  let v := run p
  let t := v.1.1
  (v,if t.1 then [] else agenda (((t.2.2.1,t.2.2.2.2),p.2),root))

section
open ComputableInPolyTime
attribute [local irreducible] encUnary encNat encRat encList encPair run agenda

theorem stages_poly (root : ℕ) :
    ComputableInPolyTime (stages root) suppliedEncoding (encPair recordEnc agendaEnc) := by
  have ho := run_poly.fst'.fst'.snd'.snd'
  have hp := (ho.fst'.prod ho.snd'.snd').prod (snd matrixEncoding vectorEncoding)
  have hs := ComputableInPolyTime.ite run_poly.fst'.fst'.fst' (const [])
    (agenda_poly.comp (hp.prod (const root)))
  exact run_poly.prod hs
end

variable {n : ℕ} {c : Prices n} {xs : List ℚ}

def CompleteList (hn : 0 < n) (r : Fin n) (d : Bands (realCost c) (edgeVec n xs))
    (M : List ℚ) (a : Agenda) : Prop :=
  a.map Prod.fst = M ∧ Covers d M ∧
  (∀ row ∈ a, ∀ U, U ∈ readFamily n row.2 ↔
     U ∈ (ofBands d hn).sets ∧ initKeep (edgeVec n xs) r (Retention.eta row.1) U) ∧
  ∀ z ∈ Set.Ico (0:ℝ) 1, ∃ row ∈ a, (row.1:ℝ) ∈ Set.Ioo (0:ℝ) 1 ∧
    ∀ U, U ∈ readFamily n row.2 ↔
      U ∈ (ofBands d hn).sets ∧ initKeep (edgeVec n xs) r (Retention.eta z) U

theorem list_correct (hn : 3 ≤ n) (hc : Metric c)
    (hl : xs.length = (edgePairs n).length) (hx : IsHeldKarpFeasible (edgeVec n xs))
    {d : Bands (realCost c) (edgeVec n xs)} {s : ℚ} (hs : (s:ℝ) = d.u) (r : Fin n) :
    CompleteList (by omega) r d (sweep ((input c,s),xs)) (agenda (((input c,s),xs),r.val)) := by
  refine ⟨?_,covers_sweep hn hc hl hx hs,?_,fun _ hz => agenda_covers (by omega) hc hl hx hs r hz⟩
  · simp [agenda,Function.comp_def]
  intro row hrow U
  obtain ⟨m,_,rfl⟩ := List.mem_map.mp hrow
  exact initial_iff (by omega) hc hl hx hs r m U

def StageSpec (hn : 3 ≤ n) (r : Fin n) (c : Prices n) (xs : List ℚ)
    (hx : IsHeldKarpFeasible (edgeVec n xs)) (pair : RunRecord × Agenda) : Prop :=
  let t := pair.1
  let out := t.1.1
  let L := TSPGap.lpCost (realCost c) (edgeVec n xs)
  JointComparison hn c xs hx t.2.2 ∧
  if out.1 then L = 0 ∧ t.2.1 = [] ∧ pair.2 = []
  else
    ∃ Z : ℚ, 0 < Z ∧ (Z : ℝ) = L ∧ out.2.2.1 = input (divided c Z) ∧
      ∃ hd : Metric (divided c Z),
      ∃ hu : TSPGap.lpCost (realCost (divided c Z)) (edgeVec n xs) = 1,
      ∃ T, Prim.Optimal c out.2.2.2.1 T ∧
      ∃ ht : TSPGap.IsKruskal (-(realCost (divided c Z))) T,
      let s := out.2.2.2.2
      let g := Grid.metricData hn (metric_gap hd) (Near.feasible_gap hx) hu ht
      ∃ hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (Column.mu:ℝ),
      let d := Bands.fromShift (realCost (divided c Z)) (edgeVec n xs) s hs
      (Column.Q:ℝ)*g.H s + (Column.P:ℝ)*g.D s - g.residual s <
        (Column.Hrho:ℝ)*((Column.Q:ℝ)*(1 - ∑ e ∈ T, realCost (divided c Z) e) +
          (Column.P:ℝ)*(Column.u:ℝ)^2/2) ∧
      Exhaustive d hx t.1.2 ∧ CompleteList (by omega) r d t.2.1 pair.2

attribute [local irreducible] constructForest bothSolve

def report (r : ℕ) (xs : List ℚ) (t : ShiftMachine.Construction) (b : List ℕ) :
    RunRecord × Agenda :=
  let z := ((t.1.2.2.1,t.1.2.2.2.2),xs)
  ((t,if t.1.1 then [] else sweep z,b),if t.1.1 then [] else agenda (z,r))

theorem report_spec (hn : 3 ≤ n) (r : Fin n)
    (hl : xs.length = (edgePairs n).length) (hx : IsHeldKarpFeasible (edgeVec n xs))
    (t : ShiftMachine.Construction) (b : List ℕ)
    (h : Constructed hn c xs hx t) (hb : JointComparison hn c xs hx b) :
    StageSpec hn r c xs hx (report r.val xs t b) := by
  dsimp only [StageSpec,report]
  refine ⟨hb,?_⟩
  dsimp only [Constructed] at h
  split at h <;> rename_i he
  · simp only [ite_eq_left he]
    exact ⟨h.1,trivial,trivial⟩
  simp only [ite_eq_right he]
  obtain ⟨z,hz,hz',hm,hd,hu,T,hT,ht,ok,hf⟩ := h
  refine ⟨z,hz,hz',hm,hd,hu,T,hT,ht,ok.1,ok.2.2,hf,?_⟩
  rw [hm]
  exact list_correct hn hd hl hx rfl r

theorem stages_spec (hn : 3 ≤ n) (r : Fin n) (hc : Metric c)
    (hl : xs.length = (edgePairs n).length) (hx : IsHeldKarpFeasible (edgeVec n xs)) :
    StageSpec hn r c xs hx (stages r.val (input c,xs)) :=
  report_spec hn r hl hx (constructForest (input c,xs)) (bothSolve (input c,xs))
    (constructForest_spec hn hc hl hx) (bothSolve_machine.2 hn c hc _ hl hx)

/-- The first city can serve as the fixed root. The entire program
receives just c and x. Each arithmetic entry has its own denominator. -/
theorem stages_matrices :
    (∃ cert : TM2ComputableInPolyTime suppliedEncoding (encPair recordEnc agendaEnc) (stages 0),
      ∀ i, Finite (cert.tm.Γ i)) ∧
    ∀ {k : ℕ} (hn : 3 ≤ k) (d x : Fin k → Fin k → ℚ)
      (cs : ∀ i j, d i j = d j i) (_ : ∀ i j, 0 ≤ d i j)
      (_ : ∀ i, d i i = 0) (_ : ∀ i j l, d i l ≤ d i j + d j l)
      (_ : ∀ i j, x i j = x j i) (_ : ∀ i j, 0 ≤ x i j) (_ : ∀ i, x i i = 0)
      (_ : ∀ i, ∑ j, x i j = 2)
      (_ : ∀ S : Finset (Fin k), S.Nonempty → S ≠ univ → 2 ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, x i j),
      let C : Prices k := Sym2.lift ⟨d,cs⟩
      ∃ hx : IsHeldKarpFeasible (edgeVec k (lpEntries x)),
        StageSpec hn ⟨0,by omega⟩ C (lpEntries x) hx (stages 0 (matrixInput d x)) := by
  refine ⟨compile (stages_poly 0),?_⟩
  intro k hn d x cs cn cd ct xs xn xd deg cuts
  let C : Prices k := Sym2.lift ⟨d,cs⟩
  have hd : Metric C := Poly.matrix_metric cs cn cd ct
  have hx := feasible_entries x xs xn xd deg cuts
  exact ⟨hx,stages_spec hn ⟨0,by omega⟩ hd (entries_length x) hx⟩

end Reservations.Paper

#print axioms Reservations.Paper.stages_matrices
