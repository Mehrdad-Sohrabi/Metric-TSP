import Shift.Key
import Shift.MarkTime
import Shift.RankTime
import Shift.GlobalOrder
import Reservations.PairConstruction

/-!
# The actual priority tree of the computed schedules

The output is a list of tree edges. The decoded edges form a global
greedy tree for the exact lexicographic priority in PairKruskal. Thus
the parent construction can split this tree into a reservation plan.
-/
namespace Reservations.ShiftMachine
open Turing Turing.MultiTapeTM Bands

abbrev jobEnc := encPair Cells.queryEnc eventListEnc

def priorityTree (p : Job) := Prim.tree (matrix (Cells.count p.1) (programKey p))

def directedTree (p : Environment) :=
  let data := schedules (p.1.1,p.2) p.1.2
  (data,priorityTree (p.1,historyRows data))

section
open ComputableInPolyTime
attribute [local irreducible] encUnary encRat encNat encList encPair mark highest scaleAt value

theorem stageMark_poly :
    ComputableInPolyTime (fun p : (ℕ × ℚ × Prim.Pair) × List Event =>
      stageMark p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair markInput eventListEnc) markEnc :=
  highest_poly.comp (mapWith mark_poly (fst markInput eventListEnc) (snd markInput eventListEnc))

theorem bandValue_poly :
    ComputableInPolyTime (fun p : ℚ × ℚ => bandValue p.1 p.2) (encPair encRat encRat) encRat :=
  ite_decide (rat_lt' (const 0) (snd encRat encRat)) scale_poly (const 0)

attribute [local irreducible] stageMark bandValue

theorem programKey_poly : ComputableInPolyTime (fun p : Job × Prim.Pair => programKey p.1 p.2)
    (encPair jobEnc Price.pairEnc) keyEnc := by
  have hp := fst jobEnc Price.pairEnc
  have he := snd jobEnc Price.pairEnc
  have hq := value_poly.comp (hp.fst'.fst'.prod he)
  have ht := bandValue_poly.comp (hp.fst'.snd'.prod hq)
  have hn := Cells.count_poly.comp hp.fst'
  have hm := stageMark_poly.comp ((hn.prod (ht.prod he)).prod hp.snd')
  exact ht.prod (hm.fst'.prod (hm.snd'.prod hq))

theorem priorityTree_poly : ComputableInPolyTime priorityTree jobEnc edgesEncoding :=
  Prim.tree_poly.comp (matrix_poly (f := programKey)
    (Cells.count_poly.comp (fst Cells.queryEnc eventListEnc)) programKey_poly)

theorem directedTree_poly : ComputableInPolyTime directedTree envEnc
    (encPair layoutEnc edgesEncoding) := by
  have hq := fst Cells.queryEnc vectorEncoding
  have hx := snd Cells.queryEnc vectorEncoding
  have hd := schedules_poly.comp ((hq.fst'.prod hx).prod hq.snd')
  exact hd.prod (priorityTree_poly.comp (hq.prod (historyRows_poly.comp hd)))

end

open MetricTSP
variable {n : ℕ} {c : Prices n} {x : Vec n} {d : Bands (realCost c) x}
  {hx : x ∈ TSPGap.subtourLP n} {P : Schedules d hx} {s : ℚ} {data : Layout}

def TreeFor (P : Schedules d hx) (es : Edges) : Prop :=
  ∃ T : Prim.Links n, Represents es T.val ∧ Greedy P.priorityKey T ∧ Nonempty (P.Realized T)

theorem tree_spec (hn : 0 < n) (hc : Metric c) (hs : (s:ℝ) = d.u) (hr : Coverage P data) :
    TreeFor P (priorityTree ((input c,s),historyRows data)) := by
  obtain ⟨T,ht,hg⟩ := rank_tree hn (programKey_eq hc hs hr)
  have h := global_order P hg
  dsimp only [priorityTree]
  rw [Cells.count_input]
  exact ⟨T,ht,h,P.construct h⟩

theorem directedTree_machine :
    Machine envEnc (encPair layoutEnc edgesEncoding) directedTree ∧
    ∀ {k : ℕ}, 0 < k → ∀ b : Prices k, Metric b → ∀ ys : List ℚ,
      ys.length = (edgePairs k).length → ∀ hy : IsHeldKarpFeasible (edgeVec k ys),
      ∀ g : Bands (realCost b) (edgeVec k ys), ∀ a : ℚ, (a:ℝ) = g.u →
      let out := directedTree ((input b,a),ys)
      ∃ Q : Schedules g (Near.feasible_gap hy), Records Q out.1 ∧ TreeFor Q out.2 := by
  refine ⟨compile directedTree_poly,?_⟩
  intro k hn b hb ys hl hy g a ha
  obtain ⟨Q,hQ⟩ := all_records hb (schedules_spec hn hb hl hy ha)
  exact ⟨Q,hQ,tree_spec hn hb ha hQ.coverage⟩

end Reservations.ShiftMachine
