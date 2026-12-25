import Reservations.QSingleCost

/-! # §13. Decode the actually selected double mask at the Q owner -/
noncomputable section
namespace Reservations.Selection.System.Transfer.QDouble
open Finset Parity Classical LocalBits Signed Signed.Table UpperPanel
set_option maxHeartbeats 6500000
set_option maxRecDepth 18000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
  [Fintype J] {j : J} {Z : D.Family} {r : A}
  {x : Mask A} {s : J → Bool}

theorem prior_of_key : ∀ u c h f k : F, ∀ w b g : Bool, u = c →
    (doubleCovered (fourKey u c h f k w b g) = true ∨
       doubleCovered (fourKey (u+(c+f)) f k c h (!w) g b) = true) →
      priorCover u c h f k w b g = true := by decide +kernel

theorem prior_of_physical (hh : D.Distinct) (P : ResidualPair D r) (mark : D.mark j = r)
    (z : x r = 0) (h : (Z j).protectedAt x s) : prior P x s = true := by
  have u : x (D.value P.k P.d) = x (D.value P.t P.e) := by
    rw [P.left,map_add] at z
    exact add_right_cancel (z.trans (double_zero _).symm)
  subst r
  cases hp : Z j with
  | empty no => exact (no ⟨_,_,_,_,P.tk,P.left⟩).elim
  | single v => exact (v.single ⟨_,_,_,_,_,_,P.tk,P.zk,P.left,P.right⟩).elim
  | double p =>
    rw [hp,Profile.protectedAt,protectedPair] at h
    have y := code_double p
    have v : doubleCovered ((Profile.double p).item x s).key = true := h.resolve_left
      (fun w => by rcases w.1 with a|a <;> omega) |>.2
    unfold prior
    apply prior_of_key _ _ _ _ _ _ _ _ u
    rcases key_match hh P p x s with e|e
    · rw [e,key_eq] at v
      exact .inl v
    rw [e,key_eq] at v
    simp only [ResidualPair.swap,← D.mark_partner P.k P.d,map_add,P.owner] at v
    right
    rw [←flip_flag]
    exact v

end Reservations.Selection.System.Transfer.QDouble
#print axioms Reservations.Selection.System.Transfer.QDouble.prior_of_physical
