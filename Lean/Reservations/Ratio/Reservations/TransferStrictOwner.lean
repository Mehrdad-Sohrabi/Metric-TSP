import Reservations.PrimaryLocalHigh

/-!
# Coverage of the unique residual owner

On the strict event both bits in the owner's representation coincide.
The Boolean test detects precisely when the resulting two digits
form a protected panel. With a single representation the row pair
used by the charge and the owner's actual panel must coincide.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Signed Signed.Table UpperPanel Classical
set_option maxHeartbeats 1450000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j y : J} {q : D.SinglePair j}

def strictCover (u j h : F) (w b : Bool) :=
  (decide (j = 0) || decide (h = 0)) &&
  (decide (u = 0) || (decide (j = 0) && decide (h = 0))) &&
  ((w || decide (j ≠ 0)) == (b || decide (h ≠ 0)))

theorem strictCover_iff : ∀ u j h : F, ∀ w b : Bool,
    strictCover u j h w b = true ↔
      protectedPair 100 (10 * digit u h b + digit u j w) := by
  unfold protectedPair
  decide +kernel

theorem strict_paid (hh : D.Distinct) (Z : D.Family) (B : RowPair D (row q))
    (once : ¬twice D (row q)) (mark : D.mark y = row q) (x : Mask A) (s : J → Bool)
    (eq : x (row q) = 0)
    (h : strictCover (x (D.value B.u B.a)) (x (D.mark B.u)) (x (D.mark B.t))
      (decide (s B.u = B.a)) (decide (s B.t = B.b)) = true) : (Z y).protectedAt x s := by
  cases hz : Z y with
  | empty no => exact (no ⟨B.u,B.t,B.a,B.b,B.lt,mark.trans B.eq⟩).elim
  | double p =>
    apply False.elim
    apply once
    refine ⟨p.i,fun c => ?_⟩
    obtain ⟨t,d,l,e⟩ := p.rep_any c
    exact ⟨t,d,l,mark.symm.trans e⟩
  | single p =>
    let W : RowPair D (row q) :=
      ⟨p.k,p.i,p.c,p.b,p.earlier,mark.symm.trans (p.pair.trans (add_comm _ _))⟩
    have same := B.unique_single hh once W
    rw [same] at h
    have active : x (D.value p.i p.b) = x (D.value p.k p.c) := by
      rw [← mark,p.pair,map_add] at eq
      exact add_right_cancel (eq.trans (double_zero _).symm)
    rw [Profile.protectedAt,cover_as_hundred,single_key]
    unfold symbol
    rw [active]
    exact (strictCover_iff _ _ _ _ _).mp h

end Reservations.Selection.System.Transfer
#print axioms Reservations.Selection.System.Transfer.strict_paid
