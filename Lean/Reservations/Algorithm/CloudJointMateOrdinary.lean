import CloudJointMatePost
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Ordinary instructions use the unretained link, unless the alternate
purchase has lower cost. All lookups use the post-filter indices. -/

namespace Reservations.Paper.Cable.Mate.Post
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Grid Assembly.Discount.Cutoff Spokes Flex
open Incidence Incidence.Plan Incidence.Plan.Interleaved
set_option maxHeartbeats 2250000
set_option maxRecDepth 12000
set_option quotPrecheck false

def receipt (q : Market.Quotes) (taken : Rows) (O : List Order) (j : ℕ) : Cable.Source :=
  let o := O.getD j default
  let p := pair o
  let r := if ChoicesAt.equal (taken.getD j (0,0)) p.2.1 then p.2.2 else p.2.1
  (Receipt.lowPrice q r o.2.2.2.2.2.1,p.1,Receipt.pairs p.1 (unmask o.2.2.2.1))

def receipts (q : Market.Quotes) (taken : Rows) (O : List Order) :=
  (List.range O.length).map (receipt q taken O)

def retained (a : OldRows.Program) (Y : Forest) (es : Rows) :=
  replay (es,ordinary a Y)

noncomputable section
open scoped Classical
variable {n m : ℕ} {P : Plan n m} {c : Vec n} {G : Edges n} {q : Market.Quotes}
  {O : List Order} {a : OldRows.Program} {Y : Forest} {es : Rows}

attribute [local irreducible] pair ChoicesAt.equal Receipt.pairs Receipt.lowPrice
  unmask replay purchases

theorem receipt_spec {g : Fin m → Order} {i : Fin m} {taken : Rows}
    (sale : AtPlan P i (g i)) (rates : Receipt.Tariff c q)
    (kept : Names (causalPairs G P.a P.b P.U i) (taken.getD i.val (0,0))) :
    ChoicesAt.Good (ChoicesAt.cheaper c (causalReserved G P.a P.b P.U i) (P.alt i))
      (P.U i) (P.S i) (receipt q taken ((List.finRange m).map g) i.val) := by
  have hit : ((List.finRange m).map g).getD i.val default = g i := by
    simp [List.getD_eq_getElem?_getD,i.isLt]
  rw [receipt,hit,sale.allowed]
  refine ⟨Receipt.compare_spec rates ?_ sale.swap,sale.left,Receipt.pairs_spec sale.left sale.center⟩
  rw [if_congr (ChoicesAt.equal_iff kept sale.mate) rfl rfl,causalReserved]
  split
  · exact sale.link
  exact sale.mate

theorem ordinary_read (sales : Sales P (purchases a Y)) :
    ∃ p, ValidRows P.a P.b P.U p ∧ ordinary a Y = (descending m m).map p := by
  obtain ⟨g,eq,fit⟩ := sales
  refine ⟨pair ∘ g,⟨fun i => (fit i).left,fun i => (fit i).mate,fun i => (fit i).link⟩,?_⟩
  rw [ordinary,eq,List.map_map,←MarkerBuild.descending_reverse,List.reverse_reverse]

theorem ordinary_paid (sales : Sales P (purchases a Y)) (rates : Receipt.Tariff c q)
    (record : Copies G es) :
    Copies (G + copies univ (causalPairs G P.a P.b P.U)) (es ++ retained a Y es) ∧
    ∃ row : Fin m → Cable.Source,
      receipts q (retained a Y es) (purchases a Y) = (List.finRange m).map row ∧
      ∀ i, ChoicesAt.Good (ChoicesAt.cheaper c (causalReserved G P.a P.b P.U i) (P.alt i))
        (P.U i) (P.S i) (row i) := by
  obtain ⟨p,hp,lp⟩ := ordinary_read sales
  refine ⟨record.append (replay_spec (D:=(es,ordinary a Y)) record hp lp),?_⟩
  obtain ⟨g,eq,fit⟩ := sales
  rw [eq]
  refine ⟨fun i => receipt q (retained a Y es) ((List.finRange m).map g) i.val,?_,?_⟩
  · apply List.ext_getElem
    · simp [receipts]
    intro i hi hi'
    simp [receipts]
  intro i
  exact receipt_spec (fit i) rates (replay_lookup (D:=(es,ordinary a Y)) record hp lp i)

end
end Reservations.Paper.Cable.Mate.Post
#print axioms Reservations.Paper.Cable.Mate.Post.ordinary_paid
