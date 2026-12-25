import Shift.Finish

/-!
# Complete construction through the odd-shore forest

A witness identifies the same tree, ordered schedule, incidence plan,
and reserved labels throughout. These quantities are verified against
one deterministic output including every label on the reservation table.
-/
namespace Reservations.ShiftMachine
open MetricTSP Turing Turing.MultiTapeTM Bands

abbrev Bundle := Layout × Edges × Table × Edges
abbrev bundleEnc := encPair layoutEnc (encPair edgesEncoding (encPair tableEnc edgesEncoding))

def buildForest (p : Environment) : Bundle :=
  let t := directedTree p
  let tab := labelRows p.1.1 t.2 t.1
  (t.1,t.2,tab,reserve (t.2,tab))

section
open ComputableInPolyTime
attribute [local irreducible] encUnary encRat encNat encList encPair directedTree labelRows reserve

theorem buildForest_poly : ComputableInPolyTime buildForest envEnc bundleEnc := by
  have hm := (fst Cells.queryEnc vectorEncoding).fst'
  have ht := directedTree_poly
  have hl := labelRows_poly.comp ((hm.prod ht.snd').prod ht.fst')
  have hf := reserve_poly.comp (ht.snd'.prod hl)
  exact ht.fst'.prod (ht.snd'.prod (hl.prod hf))

end

variable {n : ℕ} {c : Prices n} {xs : List ℚ}
  {d : Bands (realCost c) (edgeVec n xs)} {s : ℚ}
  {hx : IsHeldKarpFeasible (edgeVec n xs)}

structure Built (d : Bands (realCost c) (edgeVec n xs))
    (hx : IsHeldKarpFeasible (edgeVec n xs)) (b : Bundle) where
  P : Schedules d (Near.feasible_gap hx)
  T : Prim.Links n
  Q : P.Realized T
  choice : OddChoice Q
  records : Coverage P b.1
  tree : Represents b.2.1 T.val
  greedy : Greedy P.priorityKey T
  table : ListsPlan Q b.2.2.1
  forest : Represents b.2.2.2 choice.kept
  reserved : ∀ r ∈ b.2.2.1, ∀ i, Actual Q r i → Names (forecast b.2.2.2 r) (choice.R i)

def Exhaustive (d : Bands (realCost c) (edgeVec n xs))
    (hx : IsHeldKarpFeasible (edgeVec n xs)) (b : Bundle) : Prop :=
  ∃ v : Built d hx b, ∀ R, (v.P.localPlan R).Full

attribute [local irreducible] directedTree labelRows reserve

lemma assemble_spec (hc : Metric c) (t : Layout × Edges)
    (h : ∃ P : Schedules d (Near.feasible_gap hx), Records P t.1 ∧ TreeFor P t.2) :
    let tab := labelRows (input c) t.2 t.1
    Exhaustive d hx (t.1,t.2,tab,reserve (t.2,tab)) := by
  obtain ⟨P,hP,T,ht,hg,_⟩ := h
  obtain ⟨Q,hQ⟩ := make_plan hc ht hg hP.coverage
  obtain ⟨o,hf,hr⟩ := reserve_spec ht hQ
  exact ⟨⟨P,T,Q,o,hP.coverage,ht,hg,hQ,hf,hr⟩,hP.full⟩

theorem buildForest_spec (hn : 0 < n) (hc : Metric c) (hl : xs.length = (edgePairs n).length)
    (hx : IsHeldKarpFeasible (edgeVec n xs)) (hs : (s:ℝ) = d.u) :
    Exhaustive d hx (buildForest ((input c,s),xs)) := by
  exact assemble_spec hc _ (directedTree_machine.2 hn c hc xs hl hx d s hs)

theorem buildForest_machine :
    Machine envEnc bundleEnc buildForest ∧
    ∀ {k : ℕ}, 0 < k → ∀ b : Prices k, Metric b → ∀ ys : List ℚ,
      ys.length = (edgePairs k).length → ∀ hy : IsHeldKarpFeasible (edgeVec k ys),
      ∀ g : Bands (realCost b) (edgeVec k ys), ∀ a : ℚ, (a:ℝ) = g.u →
      Exhaustive g hy (buildForest ((input b,a),ys)) :=
  ⟨compile buildForest_poly,fun hn _ hc _ hl hy _ _ hs => buildForest_spec hn hc hl hy hs⟩

end Reservations.ShiftMachine
