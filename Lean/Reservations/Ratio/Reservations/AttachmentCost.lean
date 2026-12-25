import Reservations.Attachments

/-!
# Pricing both kinds of reservation with a single join

The attachment gain uses the actual forbidden mass of its test
shore and its actual price. The two-link tests keep their cheaper
repair rule.
-/
noncomputable section
namespace Reservations.Incidence.Plan.Attachments
open Finset TSPGap RecursiveTSP.Pricing
set_option maxHeartbeats 2000000

variable {n m k : ℕ} {c x : Vec n} {P : Plan n m} (E : Attachments P k)
    {K R : Fin m → Label n}

def forbidden (x : Vec n) (i : Fin k) := ∑ e ∈ cutEdges (E.U i) \ E.S i, x e

def benefit (x d : Vec n) (i : Fin k) := d (E.edge i) - d (E.edge i) * E.forbidden x i

def OddTests (K : Fin m → Label n) :=
  (∀ i, Odd (crossings (P.U i) (E.keep K))) ∧ (∀ i, Odd (crossings (E.U i) (E.keep K)))

theorem loopless (e) (he : e ∈ E.core) : ¬e.IsDiag :=
  P.loopless _ (by rw [E.base]; exact Multiset.mem_add.mpr (.inl he))

theorem reserved (i : Fin k) : ¬(E.edge i).IsDiag :=
  P.loopless _ (by rw [E.base]; exact Multiset.mem_add.mpr (.inr (mem_copies.mpr ⟨i,mem_univ _,rfl⟩)))

theorem tour (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (d : Vec n) (hd : ∀ e, c e ≤ d e)
    (hs : P.swapped K R) (ho : E.OddTests K) :
    TourAt c (cost d P.full + lpCost c x / 2 -
      (∑ i, both (P.rate x i) (d (P.alt i)) (d (P.a i)) (d (P.b i))) -
        ∑ i, E.benefit x d i) := by
  let rep := fun i => if d (R i) ≤ d (P.alt i) then R i else P.alt i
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
  have hb : ∀ i ∈ univ, c (rep i) ≤ bound i := by
    intro i _
    refine (hd _).trans_eq ?_
    unfold rep bound
    split
    · exact (min_eq_left (by assumption)).symm
    · exact (min_eq_right (le_of_not_ge (by assumption))).symm
  let allPrice := Sum.elim (fun i => d (E.edge i)) bound
  have h := reservation hn hc hx (E.keep K) univ (Sum.elim E.edge R)
    (Sum.elim E.edge rep) (Sum.elim E.U P.U) E.restoreSet allPrice hF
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
  obtain ⟨v,w,hw,ht⟩ := h
  refine ⟨v,w,hw,ht.trans ?_⟩
  rw [eq,E.base,cost_add c _ (copies univ _),cost_copies,Fintype.sum_sum_type,
    Fintype.sum_sum_type]
  dsimp only [Sum.elim_inl,Sum.elim_inr,restoreSet,allPrice]
  rw [sum_sub_distrib] at hsum
  simp only [cost_add,cost_copies,sum_sub_distrib,benefit,forbidden]
  have hh := cost_mono c d hd (E.keep K)
  simp only [keep,cost_add,cost_copies] at hh ⊢
  linarith only [hsum,hh]

end Reservations.Incidence.Plan.Attachments
