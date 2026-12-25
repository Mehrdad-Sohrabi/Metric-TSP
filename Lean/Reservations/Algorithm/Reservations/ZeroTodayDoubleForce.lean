import Reservations.ZeroTodayPlane
import Reservations.KeyLinks
import Reservations.OwnerStatements

/-!
# §13. Coverage at the double represented endpoint

When the top vanishes and an active companion has zero mark, the
absence of a triple forces it to agree in sign with its top. If
either companion is active, the double panel is covered.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Classical Signed.Table
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k M i y : J} {d b p : Bool} {x : Mask A} {s : J → Bool}

theorem match_bit {a b : Bool} (odd : ¬Even (pop a + pop b + 1)) : a = b := by
  cases a <;> cases b <;> first | rfl | exact (odd (by decide)).elim

theorem active_match (top : D.Top (D.ht M) (D.mark j)) (lo : D.ht i < D.ht M)
    (lt : D.ht y < D.ht M)
    (eq : D.mark k = D.value M p + D.value y d) (h : uncovered D j k i b x s)
    (zero : x (D.mark M) = 0) (hy : x (D.mark y) = 0) :
    decide (s M = p) = decide (s y = d) := by
  obtain ⟨hi,hv,hs⟩ := h.1.2.2.2
  have side : D.mark j = D.value M p + (D.value y d + D.value i b) := by
    rw [h.1.2.2.1,eq,add_assoc]
  have yi : y ≠ i := by
    intro e
    subst y
    have w : x (D.value i d) = 0 := by
      by_cases db : d = b
      · exact db.symm ▸ hv
      rw [bool_neP db,←D.mark_partner,map_add,hi,hv,zero_add]
    exact h.2 (.inl ⟨h.1.1,M,p,top,by rw [cancel_left side,map_add,w,hv,zero_add],zero⟩)
  apply match_bit
  intro even
  exact h.2 (.inr ⟨h.1.1,M,y,i,p,d,b,fun e => lt.ne (congrArg D.ht e.symm),
    fun e => lo.ne (congrArg D.ht e.symm),yi,side,zero,hy,hi,by simpa [hs,pop] using even⟩)

theorem book_double : ∀ z w t : F, ∀ m a f : Bool,
    (w = 0 ∨ t = 0) → (w = 0 → m = a) → (t = 0 → (!m) = f) →
    doubleCovered (1000*digit z 0 m + 100*digit z w a +
      10*digit z 0 (!m) + digit z t f) = true := by decide +kernel

theorem double_force (P : D.Doubled k) (top : D.Top (D.ht P.i) (D.mark j))
    (lo : D.ht i < D.ht P.i) (h : uncovered D j k i b x s)
    (zero : x (D.mark P.i) = 0) (hk : x (D.mark P.k) = 0 ∨ x (D.mark P.l) = 0) :
    (Profile.double P).protectedAt x s := by
  have l := active_match top lo P.lt P.left h zero
  have r := active_match top lo P.lt' P.right h zero
  have flip : decide (s P.i = !P.d) = !decide (s P.i = P.d) := by
    cases e : s P.i <;> cases f : P.d <;> rfl
  rw [flip] at r
  have first : x (D.value P.k P.b) = x (D.value P.i P.d) := by
    have e := h.1.2.1
    rw [P.left,map_add] at e
    exact add_left_cancel (e.trans (double_zero _).symm)
  have opp : x (D.value P.i (!P.d)) = x (D.value P.i P.d) := by
    rw [←D.mark_partner,map_add,zero,add_zero]
  have second : x (D.value P.l P.c) = x (D.value P.i P.d) := by
    have e := h.1.2.1
    rw [P.right,map_add,opp] at e
    exact add_left_cancel (e.trans (double_zero _).symm)
  apply Or.inr
  refine ⟨code_double P,?_⟩
  rw [P.labels]
  unfold symbol
  rw [first,second,opp,zero,flip]
  exact book_double _ _ _ _ _ _ hk l r

end Reservations.Selection.System.Transfer.ZeroData
#print axioms Reservations.Selection.System.Transfer.ZeroData.double_force
