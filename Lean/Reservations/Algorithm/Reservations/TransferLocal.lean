import Reservations.TransferRead
import Reservations.TransferPaid

/-!
# Independence from fresh levels of the reimbursement plan

The primary tests are readable before the owner's level. A share
using that owner's state is readable at its level. This proves the
independence required for the two child adjustments.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity Classical
set_option maxHeartbeats 1450000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j : J} {n : ℕ}
    (reg : D.Regular) (hh : D.Distinct)
include reg hh

theorem single_at (le : D.ht j ≤ n) :
    D.Readable n (fun x s => D.SingleEvent x s j) := by
  refine Readable.of_eq ((readable_markZero le).comp₂ (Readable.exists' fun i =>
    Readable.exists' fun b => Readable.exists' fun a => ?_) And) (fun _ _ => rfl)
  refine Readable.static_and fun ho => Readable.static_and fun ns => Readable.static_and
    fun eq => ?_
  exact readable_positive ((single_level reg hh ho ns eq).trans_le le) b

theorem locked_at (Z : D.Family) (lt : level D j < n) :
    D.Readable n (fun x (_ : J → Bool) => locked Z j x) := by
  apply Readable.exists'
  intro p
  have h : level D j = D.ht p.k :=
    D.unique_top (D.height_top reg (hh.nz _))
      (D.repr_top p.c p.b p.earlier (p.pair.trans (add_comm _ _)))
  exact (Readable.const (Z j = .single p)).comp₂
    ((readable_markZero (D:=D) (i:=p.i) (by have := p.earlier;omega)).comp Not) And

theorem reserve_at (Z : D.Family) (lt : level D j < n) :
    D.Readable n (reserve Z j) := by
  refine (locked_at reg hh Z lt).comp₂ (Readable.exists' fun k =>
    Readable.exists' fun i => Readable.exists' fun b =>
    Readable.static_and fun low => ?_) And
  have vk := low.trans lt
  have test : D.Readable n (fun x s => D.PairEventAt x s j k i b) :=
    (mark_at reg hh lt).comp₂ ((mark_at reg hh vk).comp₂ (Readable.static_and
      fun e => readable_positive ((strict_top reg hh e low).trans_lt lt) b) And) And
  exact test.comp₂ ((protected_at reg hh vk (Z k)).comp Not) And

theorem chargeable_at {k : J} (Z : D.Family) (lj : level D j < n) (lk : level D k < n) :
    D.Readable n (chargeable Z j k) :=
  ((Readable.const (level D k < level D j)).comp₂ (locked_at reg hh Z lj) And).comp₂
    (((upfront_at reg hh Z lk).comp Not).comp₂ ((reserve_at reg hh Z lk).comp Not) And) Or

namespace Allocation
variable (u : Allocation Z) (a : Tickets D)

theorem main_at (Z : D.Family) (le : D.ht j ≤ n) :
    D.Readable n (fun x s => main Z j x s) := by
  have h := (top_le reg hh j).trans_le le
  exact (upfront_at reg hh Z h).comp₂
    ((single_at reg hh le).comp₂ (outstanding_at reg hh Z h) Or) Or

theorem edges_at (le : D.ht j ≤ n)
    (r : ∀ k i b, D.mark j = D.mark k + D.value i b → D.ht i < D.ht j →
      D.Readable n (u.S.σ j k i b)) : D.Readable n (u.edgeMax j) := by
  refine Readable.iSup (f := u.edgeCharge j) ?_
  rintro ⟨k,i,b⟩
  by_cases eq : D.mark j = D.mark k + D.value i b
  swap
  · exact Readable.of_eq (Readable.const (0:ℝ))
      (fun x s => by simp [edgeCharge,PairEventAt,eq])
  rcases lt_or_ge (level D j) (level D k) with lt|ge
  · exact Readable.of_eq (Readable.const (0:ℝ))
      (fun x s => by simp [edgeCharge,u.later _ _ _ _ eq lt])
  have hi := seen_from_higher reg hh eq ge
  have vk := ge.trans_lt ((top_le reg hh j).trans_le le)
  have test : D.Readable n (fun x s => D.PairEventAt x s j k i b) :=
    (readable_markZero le).comp₂ ((mark_at reg hh vk).comp₂
      ((Readable.const (D.mark j = D.mark k + D.value i b)).comp₂ (readable_positive (hi.trans_le le) b) And) And) And
  have check := test.comp₂ (((protected_at reg hh vk (Z k)).comp Not).comp₂
     (chargeable_at reg hh Z ((top_le reg hh j).trans_le le) vk) And) And
  exact Readable.of_eq (check.comp₂ (r k i b eq hi) (fun t z => if t then z else 0))
    (fun x s => by unfold edgeCharge; dsimp only; split_ifs <;> rfl)

theorem due_at (le : D.ht j ≤ n)
    (r : ∀ k i b, D.mark j = D.mark k + D.value i b → D.ht i < D.ht j →
      D.Readable n (u.S.σ j k i b)) : D.Readable n (u.due a j) := by
  have h := (top_le reg hh j).trans_le le
  by_cases un : unmarked D j
  · exact Readable.of_eq ((a.read reg hh un).mono h) (fun x s => by rw [due,ite_eq_left un])
  have hp := protected_at reg hh h (Z j)
  have price := ((main_at reg hh Z le).comp ind).comp₂ (u.edges_at reg hh le r) max
  exact Readable.of_eq (hp.comp₂ price (fun p z => if p then 0 else z))
    (fun x s => by rw [due,ite_eq_right un])

theorem local_plan {N : J → Totals} (pay : u.Budget a N) (loc : u.S.Local) :
    NeedsReadable (u.plan a reg hh pay) := by
  have read (k : J) := u.due_at reg hh a (j:=k) (Nat.le_succ _) (loc k)
  refine ⟨fun k {_ _ _ _} h => h.prior (read k),fun k _ {_ _ _ _} h =>
    h.prior (read k),?_⟩
  intro k _ l δ lt z b C
  have eq (x s) : u.due a k (x+δ) s = u.due a k x s := z.same ((read k).mono lt) x s
  change D.stageMean k b C false (fun x s => |u.due a k (x+δ) s - u.due a k x s|) ≤ 1/16
  simp only [eq,sub_self,abs_zero,stageMean,mul_zero,D.mean_const]
  norm_num

end Allocation
end Reservations.Selection.System.Transfer
#print axioms Reservations.Selection.System.Transfer.Allocation.local_plan
