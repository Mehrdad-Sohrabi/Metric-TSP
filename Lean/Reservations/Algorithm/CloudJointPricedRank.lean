import CloudJointFinitePrice
import Reservations.ConnectorsRanked
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Cost of the actual output on a ranked comparison

This specializes the finite test machine to the union of ordinary
removals and connector restorations. It keeps the order of the
records, even when the two kinds are interleaved. -/
noncomputable section
namespace Reservations.Incidence.Plan.Ranked
open Finset TSPGap RecursiveTSP.Pricing Paper.Cable
set_option maxHeartbeats 1500000
set_option maxRecDepth 8200
variable {n m k : ℕ} {P : Plan n m} {K R : Fin m → Label n}
  {q : Reservations.Prices n} {x : Vec n}
  {es : Rows} {rows : List Paper.Cable.Source} (E : Ranked P k)

def substitute (d : Vec n) (R : Fin m → Label n) :=
  Sum.elim E.edge (fun i => if d (R i) ≤ d (P.alt i) then R i else P.alt i)

def PreparedRepair (d : Vec n) (K R : Fin m → Label n) (es : Rows)
    (rows : List Paper.Cable.Source) : Prop :=
  Copies (E.keep K) es ∧
    Instructions univ (E.substitute d R) (Sum.elim E.U P.U) E.restoreSet rows

theorem charged (hn : 3 ≤ n) (hq : Reservations.Metric q) (hx : x ∈ subtourLP n)
    (d : Vec n) (hd : ∀ e, realCost q e ≤ d e)
    (hs : P.swapped K R) (ho : E.OddTests K) (prog : E.PreparedRepair (realCost q) K R es rows) :
    ∃ ht : MetricTSP.IsTour n (Reservations.Price.run (input q,es,rows)),
      cycleCost q ht ≤ cost d P.full + lpCost (realCost q) x / 2 -
        (∑ i, both (P.rate x i) (d (P.alt i)) (d (P.a i)) (d (P.b i))) -
        ∑ i, E.benefit x d i := by
  let rep := fun i => if realCost q (R i) ≤ realCost q (P.alt i) then R i else P.alt i
  let bound := fun i => min (d (R i)) (d (P.alt i))
  have hF : ∀ e ∈ E.keep K, ¬ e.IsDiag := by
    intro e he
    rcases Multiset.mem_add.mp he with he|he
    · exact E.loopless _ he
    obtain ⟨i,_,rfl⟩ := mem_copies.mp he
    exact P.no_loop i ((hs i).elim (fun h => .inl h.1) (fun h => .inr (.inl h.1)))
  have hr : ∀ i, rep i = R i ∨ rep i = P.alt i := by
    intro i
    unfold rep
    split <;> simp
  have hr' : ∀ i ∈ univ, ¬ (rep i).IsDiag := by
    intro i _
    apply P.no_loop i
    rcases hr i with hi|hi
    · rw [hi]
      exact (hs i).elim (fun h => .inr (.inl h.2)) (fun h => .inl h.2)
    · exact .inr (.inr hi)
  have hb : ∀ i ∈ univ, realCost q (rep i) ≤ bound i := by
    intro i _
    refine le_trans ?_ (min_le_min (hd (R i)) (hd (P.alt i)))
    unfold rep
    split
    · exact (min_eq_left (by assumption)).symm.le
    · exact (min_eq_right (le_of_not_ge (by assumption))).symm.le
  let allPrice := Sum.elim (fun i => d (E.edge i)) bound
  have h := finite_price hn hq hx prog.1 prog.2 (Sum.elim E.edge R) allPrice hF
    (by rintro (i|i) _; exact E.reserved i; exact hr' i (mem_univ _))
    (by rintro (i|i) _; exact hd _; exact hb i (mem_univ _))
    (by rintro (i|i) _; exact ho.2 i; exact ho.1 i)
    (fun J _ _ => E.restore hs rep (fun i =>
      (hr i).imp_right (fun (eq : rep i = P.alt i) => eq.symm ▸ P.cheap i)) J)
  have eq : P.full = P.G + copies univ K + copies univ R := by
    rw [add_assoc, copies_swap _ _ _ _ hs, ← add_assoc]
    rfl
  have hsum : (∑ i, both (P.rate x i) (d (P.alt i)) (d (P.a i)) (d (P.b i))) ≤
      ∑ i, (d (R i) - bound i * ∑ e ∈ cutEdges (P.U i) \ P.S i, x e) := by
    refine sum_le_sum fun i _ => ?_
    have hEq : d (R i) - bound i * (∑ e ∈ cutEdges (P.U i) \ P.S i, x e) =
        save (P.rate x i) (d (P.alt i)) (d (R i)) := by
      unfold rate bound save
      ring
    rw [hEq]
    rcases hs i with ⟨_,h⟩|⟨_,h⟩
    · rw [h]; exact min_le_right _ _
    · rw [h]; exact min_le_left _ _
  obtain ⟨tour,ht⟩ := h
  refine ⟨tour,ht.trans ?_⟩
  rw [eq,E.base,cost_add (realCost q) _ (copies univ _),cost_copies,Fintype.sum_sum_type,
    Fintype.sum_sum_type]
  dsimp only [Sum.elim_inl,Sum.elim_inr,restoreSet,allPrice,substitute]
  rw [sum_sub_distrib] at hsum
  simp only [cost_add,cost_copies,sum_sub_distrib,benefit,forbidden]
  have hh := cost_mono (realCost q) d hd (E.keep K)
  simp only [keep,cost_add,cost_copies] at hh ⊢
  linarith only [hsum,hh]

namespace ConnectorsR

variable {E : Ranked P k} (C : ConnectorsR E)

theorem charged (hn : 3 ≤ n) (hq : Reservations.Metric q) (hx : x ∈ subtourLP n)
    (d : Vec n) (hd : ∀ e, realCost q e ≤ d e) (hs : P.swapped K R)
    (ho : ∀ i, Odd (crossings (P.U i) (E.keep K))) (h : C.decisions K)
    (prog : E.PreparedRepair (realCost q) K R es rows) :
    ∃ ht : MetricTSP.IsTour n (Reservations.Price.run (input q,es,rows)),
      cycleCost q ht ≤ cost d C.remainder + lpCost (realCost q) x / 2 -
        (∑ i, both (P.rate x i) (d (P.alt i)) (d (P.a i)) (d (P.b i))) +
          ∑ i, C.expense x d i := by
  obtain ⟨tour,ht⟩ := E.charged hn hq hx d hd hs (C.parity h ho) prog
  refine ⟨tour,ht.trans ?_⟩
  rw [full,E.base,C.base]
  simp only [expense,remainder,cost_add,cost_copies,sum_add_distrib,benefit,sum_sub_distrib,
    ←sum_filter,filter_mem_eq_inter,univ_inter]
  exact le_of_eq (by ring)
end ConnectorsR

end Reservations.Incidence.Plan.Ranked
#print axioms Reservations.Incidence.Plan.Ranked.ConnectorsR.charged
