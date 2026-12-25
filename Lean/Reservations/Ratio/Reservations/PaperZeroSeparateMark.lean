import Reservations.PaperZeroSeparateMass

/-!
# A type-zero marked lower donor

For either slot at its own mark top, the residual is below that
top and cannot be a slot. Away from the diagonal neither residual
is the upper witness mark. Hence both lower equations are
unrestricted under the extra condition on w.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.Separate.Frame
open Finset Parity LocalBits Signed Signed.Table Classical Joint
set_option maxHeartbeats 1550000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j M : J} {q : D.SinglePair j}
    (g : Frame q) (U : Window q)

def lowerRow (g : Frame q) (M : J) (b : Bool) := D.mark g.L + D.value M b

theorem lower_early (reg : D.Regular) (hh : D.Distinct)
    (m : D.ht M = level D g.L) (b : Bool) : D.Below (level D g.L) (g.lowerRow M b) := by
  rw [←m]
  exact D.translate _ (by rw [m];exact D.height_top reg (hh.nz g.L)) _

theorem row_nonzero (hh : D.Distinct) (M : J) (b : Bool) : g.lowerRow M b ≠ 0 :=
  fun h => hh.sep _ _ _ (add_right_cancel (h.trans (double_zero _).symm))

theorem row_off (reg : D.Regular) (hh : D.Distinct)
    (no : ¬D.Represented (D.mark g.L)) (m : D.ht M = level D g.L) (b : Bool) :
    D.Nonslot (g.lowerRow M b) := by
  intro k e eq
  have low := g.lower_early reg hh m b
  rw [eq,←m] at low
  have lt := D.lower_top (D.top k e) low
  exact no ⟨M,k,b,e,lt,by rw [←eq,lowerRow,add_left_comm,double_zero,add_zero]⟩

theorem W_row (no : ¬D.Represented (D.mark g.L)) (m : D.ht M = level D g.L)
    (ne : D.ht g.p.i ≠ level D g.L) (b : Bool) :
    U.coeff (g.w + g.lowerRow M b) = 0 := by
  refine g.extraZero U (g.lower_early U.reg U.hh m b)
    (g.row_off U.reg U.hh no m b _ _) ?_
  intro e
  have bad : D.value M b = D.value g.p.i g.p.b := by
    apply add_left_cancel (a:=D.mark g.L)
    exact e.trans ((g.identity).symm.trans (add_comm _ _))
  exact ne ((congrArg D.ht (D.slot_unique U.hh bad).1).symm.trans m)

theorem marked_mass (no : ¬D.Represented (D.mark g.L)) (m : D.ht M = level D g.L)
    (ne : D.ht g.p.i ≠ level D g.L) :
    U.mu (fun x _ => ind (x g.w ≠ 0) *
      ind (x (g.lowerRow M true) = 0 ∧ x (D.mark M) = 0)) = 1/8 := by
  have other : g.lowerRow M true + D.mark M = g.lowerRow M false := by
    rw [lowerRow,add_assoc,D.mark_partner]
    rfl
  refine g.lower_mask U (g.lower_early U.reg U.hh m true)
    (fun _ h => D.mark_lower _ _ (m.le.trans h))
    (g.row_nonzero U.hh M _) (U.hh.nz _) ?_ (g.W_row U no m ne _) (g.addMark U m.le) ?_
  · rw [other];exact g.row_nonzero U.hh _ _
  rw [other];exact g.W_row U no m ne _

theorem marked_offer {Z : D.Family} {P : OwnerPlan Z}
    (gd : Good g P) (hfr : FullRegimeNeed P)
    (no : ¬D.Represented (D.mark g.L)) (m : D.ht M = level D g.L)
    (x : Mask A) (s : J → Bool) (t : Bool)
    (on : ((Profile.single q).item x s).key = U.key) :
    ind (x (g.lowerRow M true) = 0 ∧ x (D.mark M) = 0) ≤
      P.src j g.L g.l x (writeBit g.p.k g.p.c t s) := by
  by_cases hit : x (g.lowerRow M true) = 0 ∧ x (D.mark M) = 0
  · obtain ⟨_,_,al,nl⟩ := g.sides_active U on
    have top : D.Top (D.ht M) (D.mark g.L) := by
      rw [m];exact D.height_top U.reg (U.hh.nz _)
    have h := zero_le_src U.reg U.hh gd.readable g.l g.belowL (no_code no) al
      (s:=writeBit g.p.k g.p.c t s) (by rw [readOther (g.diff U.hh).symm];exact nl)
    rw [ind_oneP hit]
    exact (hfr _ _ true _ _ (no_code no) top al hit.1 hit.2).ge.trans h
  rw [ind_zeroP hit]
  exact (P.src_range _ _ _ _ _).1

end Reservations.Selection.System.Transfer.Separate.Frame
