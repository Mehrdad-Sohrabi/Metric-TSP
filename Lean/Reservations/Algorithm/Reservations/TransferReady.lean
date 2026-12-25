import Reservations.TransferNormal
import Reservations.TransferSwing

/-!
# Locality of the residual edge events

For a mark at level m, coverage and the whole primary event can be
decided through level m. Thus the residual singleton between two
marks at a common top does not use either endpoint state.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Classical
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {i j k : J} {b : Bool} {n : ℕ}
    {x : Mask A} {s : J → Bool}

/-- An owner has already paid or has enough credit. -/
def settled (Z : D.Family) (j : J) (x : Mask A) (s : J → Bool) :=
  (Z j).protectedAt x s ∨ upfront Z j x s ∨ (number (Z j).code = 100 ∧ primary Z j x s)

/-- A remaining edge before the numerical split. -/
def live (Z : D.Family) (j k i : J) (b : Bool) (x : Mask A) (s : J → Bool) :=
  level D k = level D j ∧ D.PairEventAt x s j k i b ∧
    ¬settled Z j x s ∧ ¬settled Z k x s

variable (reg : D.Regular) (hh : D.Distinct)
include reg hh

theorem ordinary_level {v : A} (ha : D.Ordinary v) (ns : ¬D.slotRow v)
    (eq : D.mark j = D.value i b + v) : D.ht i ≤ level D j := by
  have hn : v ≠ 0 := by
    intro h
    rw [h,add_zero] at eq
    exact hh.sep _ _ _ eq
  obtain ⟨t,ht⟩ := reg.complete v hn
  have top : D.Top (level D j) (D.mark j) := D.height_top reg (hh.nz _)
  rcases lt_trichotomy t (D.ht i) with l|e|h
  · have lo : D.Below (D.ht i) v := fun m hm => ht.1 _ (l.trans_le hm)
    have a := top_add_below (D.top i b) lo
    rw [← eq] at a
    exact (D.unique_top a top).le
  · obtain ⟨u,hu⟩ := ha
    obtain ⟨c,hc⟩ := reg.only i u (by rw [hu,← e];exact ht)
    exact (ns ⟨i,c,hu.symm.trans hc⟩).elim
  have a := top_add_below ht (value_below_of_lt (D:=D) b h)
  rw [add_comm,← eq] at a
  exact h.le.trans (D.unique_top a top).le

theorem primary_at (Z : D.Family) (lt : level D j < n) :
    D.Readable n (primary Z j) := by
  have single : D.Readable n (fun x s => D.SingleEvent x s j) := by
    refine (mark_at reg hh lt).comp₂ (Readable.exists' fun i =>
      Readable.exists' fun b => Readable.exists' fun v => ?_) And
    exact Readable.static_and fun ha => Readable.static_and fun ns =>
      Readable.static_and fun eq => readable_positive ((ordinary_level reg hh ha ns eq).trans_lt lt) b
  have main : D.Readable n (Allocation.main Z j) :=
    (upfront_at reg hh Z lt).comp₂ (single.comp₂ (outstanding_at reg hh Z lt) Or) Or
  have strict' : D.Readable n (strict Z j) := by
    refine Readable.exists' fun k => Readable.exists' fun i => Readable.exists' fun b =>
      Readable.static_and fun low => ?_
    have vk := low.trans lt
    have test : D.Readable n (fun x s => D.PairEventAt x s j k i b) :=
      (mark_at reg hh lt).comp₂ ((mark_at reg hh vk).comp₂
        (Readable.static_and fun eq => readable_positive ((strict_top reg hh eq low).trans_lt lt) b) And) And
    exact test.comp₂ (((protected_at reg hh vk (Z k)).comp Not).comp₂
      ((locked_at reg hh Z lt).comp₂
        (((upfront_at reg hh Z vk).comp Not).comp₂ ((reserve_at reg hh Z vk).comp Not) And) Or) And) And
  exact ((protected_at reg hh lt (Z j)).comp Not).comp₂ (main.comp₂ strict' Or) And

theorem settled_at (Z : D.Family) (lt : level D j < n) :
    D.Readable n (settled Z j) :=
  (protected_at reg hh lt (Z j)).comp₂ ((upfront_at reg hh Z lt).comp₂
    ((Readable.const (number (Z j).code = 100)).comp₂ (primary_at reg hh Z lt) And) Or) Or

theorem live_at (Z : D.Family) (k i : J) (b : Bool) (lt : level D j < n) :
    D.Readable n (live Z j k i b) := by
  refine Readable.static_and fun tie => ?_
  have vk := tie.trans_lt lt
  have test : D.Readable n (fun x s => D.PairEventAt x s j k i b) :=
    (mark_at reg hh lt).comp₂ ((mark_at reg hh vk).comp₂ (Readable.static_and
      fun eq => readable_positive ((shared_below reg hh eq tie).trans lt) b) And) And
  exact test.comp₂ (((settled_at reg hh Z lt).comp Not).comp₂
    ((settled_at reg hh Z vk).comp Not) And) And

omit reg hh in
theorem live.swap (h : live Z j k i b x s) : live Z k j i b x s :=
  ⟨h.1.symm,⟨h.2.1.2.1,h.2.1.1,(cancel_right h.2.1.2.2.1).symm,h.2.1.2.2.2⟩,h.2.2.2,h.2.2.1⟩

end Reservations.Selection.System.Transfer
#print axioms Reservations.Selection.System.Transfer.live_at
