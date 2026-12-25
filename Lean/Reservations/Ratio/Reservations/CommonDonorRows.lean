import Reservations.PanelChild
import Reservations.PanelBits
import Reservations.SlotLedger

/-!
# The exceptional homogeneous test at a shared marked top

Suppose the earlier donor mark is c + v. At equal mark tops, the
exceptional coefficient pattern (normal 7) forces the later donor mark
to be v' + h_c. This rules out a double representation there. If a
single representation z + v exists, then h_v = z + h_c. The earlier
donor mark is outside its span by freshness of the c and z pairs.
-/
noncomputable section
namespace Reservations.Selection
open Finset Parity Signed Signed.Table LocalBits
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

def threeCode (a b c : F) : ℕ := a.val + 2*b.val + 4*c.val

theorem threeCode_seven : ∀ a b c : F, threeCode a b c = 7 →
    a = 1 ∧ b = 1 ∧ c = 1 := by decide +kernel

namespace System
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}

def normalS (u : Fin 4 → F) :=
  threeCode (u 0 + u 2) (u 1) (u 3)

theorem pair_expand {i k : J} {b c : Bool} (u : Fin 4 → F) :
    combination (D.pairRows i k b c) u = u 0 • D.value i b + u 1 • D.mark i +
      u 2 • D.value k c + u 3 • D.mark k := by
  change (∑ t, u t • D.pairRows i k b c t) = _
  rw [Fin.sum_univ_four]
  rfl

theorem pair_high_coeff {i k : J} {b c : Bool} (lt : D.ht i < D.ht k)
    (u : Fin 4 → F) {a : A} (ha : D.Top (D.ht k) a)
    (h : combination (D.pairRows i k b c) u = a) : u 2 = 1 := by
  have h' := congrArg (D.test (D.ht k)) h
  simpa [pair_expand,map_add,map_smul,(D.top i b).1 _ lt,
    D.mark_lower i _ lt.le,(D.top k c).2,D.mark_lower k _ le_rfl,ha.2] using h'

theorem normal7_form {i : J} (P : D.SinglePair i) {a : A}
    (ha : D.Top (D.ht P.k) a) {u : Fin 4 → F}
    (h : combination (D.pairRows P.i P.k P.b P.c) u = a) (h7 : normalS u = 7) :
    a = D.value P.k (!P.c) + D.mark P.i := by
  have h2 := pair_high_coeff P.earlier u ha h
  obtain ⟨h02,h1,h3⟩ := threeCode_seven _ _ _ h7
  have h0 : u 0 = 0 := by
    rw [h2] at h02
    exact add_right_cancel (h02.trans (zero_add _).symm)
  rw [pair_expand,h0,h1,h2,h3,zero_smul,zero_add,one_smul,one_smul,one_smul,
    ← D.partner P.k P.c,add_assoc,← add_assoc (D.value P.k P.c),double_zero,zero_add] at h
  exact h.symm.trans (add_comm _ _)

theorem no_opposite_repr (hh : D.Distinct) {i k l t : J} {b c d : Bool}
    {a : A} (ht : D.Top (D.ht k) a)
    (hform : a = D.value k (!b) + D.mark i)
    (hl : D.ht l < D.ht t) (he : a = D.value t d + D.value l c)
    (hb : d = !b) : False := by
  obtain rfl := D.inj (D.unique_top ht (D.repr_top d c hl he))
  rw [hb] at he
  exact hh.sep i l c (add_left_cancel (hform.symm.trans he))

theorem normal7_no_double (hh : D.Distinct) {i j : J} (P : D.SinglePair i)
    (ht : D.Top (D.ht P.k) (D.mark j))
    (hform : D.mark j = D.value P.k (!P.c) + D.mark P.i)
    (W : D.Doubled j) : False := by
  by_cases h : W.d = !P.c
  · exact no_opposite_repr hh ht hform W.lt W.left h
  · exact no_opposite_repr hh ht hform W.lt' W.right (by
      cases h₁ : W.d <;> cases h₂ : P.c <;> simp_all)

theorem pair_cross_not_span (hh : D.Distinct) {i k l : J} {b c d : Bool}
    (hl : D.ht l < D.ht k) (hi : D.ht i < D.ht k)
    (hmark : D.mark k = D.value l d + D.mark i) :
    ∀ u : Fin 4 → F, combination (D.pairRows l k d c) u ≠ D.value i b + D.value k c := by
  have hne : i ≠ l := by
    intro hil
    subst l
    rw [← D.partner i d,← add_assoc,double_zero,zero_add] at hmark
    exact hh.sep k i (!d) hmark
  intro u hu
  have ht := D.repr_top c b hi (add_comm (D.value i b) (D.value k c))
  have h2 := pair_high_coeff hl u ht hu
  rw [pair_expand,h2,one_smul,hmark,smul_add,add_right_comm] at hu
  have he := add_right_cancel hu
  let x : Fin 4 → F := ![0,u 3,u 0 + u 3,u 1]
  let y : Fin 4 → F := ![1,0,0,0]
  have hx : combination (D.pairRows i l b d) x = combination (D.pairRows i l b d) y := by
    rw [pair_expand,pair_expand]
    simp only [x,y,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
      Matrix.cons_val_three,Matrix.tail_cons,Matrix.head_cons,one_smul,zero_smul,
      add_zero,zero_add,add_smul]
    exact (by convert he using 1; abel)
  have eq := congrFun ((D.pair_fresh hh hne b d).inj hx) 0
  exact zero_ne_one eq

theorem normal7_outside (hh : D.Distinct) {i j : J} (P : D.SinglePair i)
    (ht : D.Top (D.ht P.k) (D.mark j))
    (hform : D.mark j = D.value P.k (!P.c) + D.mark P.i) (W : D.SinglePair j) :
    ∀ u : Fin 4 → F, combination (D.pairRows W.i W.k W.b W.c) u ≠ D.mark i := by
  have hw := W.pair.trans (add_comm _ _)
  have hidx := D.inj (D.unique_top (D.repr_top W.c W.b W.earlier hw) ht)
  have hc : W.c = P.c := by
    by_contra h
    exact no_opposite_repr hh ht hform W.earlier hw (by
      cases h₁ : W.c <;> cases h₂ : P.c <;> simp_all)
  have hl := W.earlier
  rw [hidx,hc] at hw
  rw [hidx] at hl
  have hmark : D.mark P.k = D.value W.i W.b + D.mark P.i := by
    rw [← D.partner P.k P.c]
    have he := congrArg (· + D.mark P.i) (hw.symm.trans hform)
    rw [add_assoc (D.value P.k (!P.c)),double_zero,add_zero] at he
    rw [← he,← add_assoc,← add_assoc,double_zero,zero_add]
  rw [hidx,hc,P.pair]
  exact pair_cross_not_span hh hl P.earlier hmark

end System
end Reservations.Selection
