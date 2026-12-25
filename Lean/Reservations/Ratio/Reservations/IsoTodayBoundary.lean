import Reservations.IsoTodayPlane
import Reservations.IsoTodayCircuit

/-!
# §13, excluding the singleton mark when W is not a slot

The argument is simultaneous for the exceptional low single representation
and the high double representation with unrepresented lower donor.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.Isolated
open Finset Parity LocalBits Classical
open Cover.CycleTree (Represents)
set_option maxHeartbeats 3300000
set_option maxRecDepth 12000
set_option linter.unusedSectionVars false
variable {I J A V : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j y i : J} {b : Bool} {q : D.SinglePair j}
    (hh : D.Distinct)

structure LowerPair (q : D.SinglePair j) where
  u : J
  t : J
  a : Bool
  b : Bool
  lt : D.ht t < D.ht u
  eq : tailRow q = D.value u a + D.value t b

structure Boundary (q : D.SinglePair j) (y i : J) (b : Bool) : Prop where
  sameTop : D.Top (D.ht q.k) (D.mark y)
  earlier : D.ht i < D.ht q.k
  unrepresented : ¬D.Represented (D.mark y)
  link : D.mark j = D.mark y + D.value i b

variable (B : LowerPair q) (bd : Boundary q y i b)

theorem identity (q : D.SinglePair j) : tailRow q = D.mark j + D.value q.k (!q.c) := by
  rw [tailRow,q.pair,add_assoc,D.partner,add_comm]

theorem cancelL {x y z : A} (e : x = y + z) : x + y = z := by
  rw [e,add_comm y,add_assoc,double_zero,add_zero]

theorem cancelR {x y z : A} (e : x = y + z) : x + z = y := by
  rw [e,add_assoc,double_zero,add_zero]

theorem index_ne {u t : J} (lt : D.ht t < D.ht u) : u ≠ t :=
  fun h => lt.ne (congrArg D.ht h.symm)

theorem separate (hh : D.Distinct) (k : J) (d : Bool) :
    D.value k d ≠ D.value k (!d) := by
  intro h
  have m := (D.slot_unique hh h).2
  cases d <;> contradiction

theorem pivot_low : D.ht B.u < D.ht q.k :=
  D.lower_top (D.repr_top _ _ B.lt B.eq) (D.below_add
    (D.mark_lower q.k) (fun m hm => (D.top q.i q.b).1 m (q.earlier.trans_le hm)))

include bd in
theorem neighbor_row :
    D.mark y = D.value q.k (!q.c) + tailRow q + D.value i b := by
  have eq : D.value q.k (!q.c)+tailRow q = D.mark j := by
    rw [identity,add_comm _ (D.mark j + _), add_assoc,double_zero,add_zero]
  rw [eq]
  exact (cancelR bd.link).symm

include bd in
theorem avoids_pair : D.value i b ≠ D.value B.u B.a ∧
    D.value i b ≠ D.value B.t B.b := by
  have lt := pivot_low B
  constructor
  · intro e
    apply bd.unrepresented
    rw [neighbor_row bd,add_assoc,e,cancelL B.eq]
    exact ⟨_,_,_,_,B.lt.trans lt,rfl⟩
  intro e
  apply bd.unrepresented
  rw [neighbor_row bd,add_assoc,e,cancelR B.eq]
  exact ⟨_,_,_,_,lt,rfl⟩

include hh in
theorem lower_nonpartner
    (layout : D.ht q.i < D.ht B.u ∨ ¬ D.Represented (D.mark q.i))
    (e : W q = D.mark i) : D.value B.t B.b ≠ D.value i (!b) := by
  intro equal
  have il : D.ht i < D.ht B.u := by
    rw [← (D.slot_unique hh equal).1]
    exact B.lt
  have mk : D.mark q.i = D.value B.u B.a + D.value i b := by
    have e' := e
    rw [W,B.eq,equal,← D.partner i b,← add_assoc] at e'
    have eq := add_right_cancel e'
    exact (cancelL (show D.value i b = D.value B.u B.a + D.mark q.i by
      rw [add_comm]; exact eq.symm)).symm.trans (add_comm _ _)
  rcases layout with lt|no
  · exact (lt.asymm (D.lower_top (D.repr_top _ _ il mk) (D.mark_lower q.i)))
  exact no ⟨_,_,_,_,il,mk⟩

theorem dependence (e : W q = D.mark i) (b : Bool) :
    D.value q.i q.b + D.value B.t B.b + D.value i b =
      D.value B.u B.a + D.value q.i (!q.b) + D.value i (!b) := by
  have eq : D.mark q.i + (D.value B.u B.a + D.value B.t B.b) = D.mark i := by
    rw [← B.eq]; exact e
  rw [← D.mark_partner q.i q.b,← D.mark_partner i b,← eq]
  calc
    _ = D.value q.i q.b + D.value B.t B.b + D.value i b +
        ((D.value B.u B.a + D.value B.u B.a) + (D.mark q.i + D.mark q.i)) := by
      rw [double_zero,double_zero,add_zero,add_zero]
    _ = _ := by ac_rfl

variable [Fintype I] {l : I → V × V} (hg : Represents l D.raw univ)
include hh bd hg

theorem not_mark (un : q.i ≠ B.u) (cn : q.i ≠ B.t)
    (layout : D.ht q.i < D.ht B.u ∨ ¬ D.Represented (D.mark q.i))
    (ne : q.i ≠ i) : W q ≠ D.mark i := by
  intro e
  have il := bd.earlier
  have ul := pivot_low B
  have cl := B.lt.trans ul
  have cs := avoids_pair B bd
  have yz := bd.sameTop
  let d : J → Bool := fun _ => false
  have pa : D.IsoPresentAt d (D.ht q.k) (D.value q.i q.b + D.value q.k q.c) := by
    rw [← q.pair]
    exact D.iso_mark_present d q.below (top_owner q).1
  have py : D.IsoPresentAt d (D.ht q.k) (D.value q.i q.b + D.value q.k q.c + D.value i b) := by
    rw [← q.pair,cancelR bd.link]
    exact D.iso_mark_present d (D.lower_top yz (D.mark_lower y)) yz.1
  have pv : D.IsoPresentAt d (D.ht q.k)
      (D.value q.i q.b + D.value B.t B.b + D.value q.k q.c + D.value B.u B.a) := by
    have sum : D.value q.i q.b + D.value B.t B.b + D.value q.k q.c + D.value B.u B.a =
        D.value q.k (!q.c) := by
      calc
        _ = D.mark j + tailRow q := by rw [q.pair,B.eq]; ac_rfl
        _ = _ := by rw [identity, ← add_assoc, double_zero, zero_add]
    rw [sum]
    exact D.iso_slot_present d le_rfl _
  exact circuit hg hh
    ⟨q.i,q.b,q.earlier,rfl⟩ ⟨B.t,B.b,cl,rfl⟩ ⟨i,b,il,rfl⟩
    ⟨B.u,B.a,ul,rfl⟩ ⟨q.i,!q.b,q.earlier,rfl⟩ ⟨i,!b,il,rfl⟩
    (fun z => un (D.slot_unique hh z).1) (separate hh _ _) (fun z => ne (D.slot_unique hh z).1)
    (fun z => (index_ne B.lt) (D.slot_unique hh z).1.symm)
    (fun z => cn (D.slot_unique hh z).1.symm)
    (lower_nonpartner hh B layout e)
    cs.1 (fun z => ne (D.slot_unique hh z).1.symm) (separate hh _ _)
    (fun z => cn (D.slot_unique hh z).1) (fun z => ne (D.slot_unique hh z).1) cs.2.symm
    (dependence B e b) (D.top q.k q.c).2 (D.iso_slot_present d le_rfl q.c) pa py pv

end Reservations.Selection.System.Transfer.Isolated
#print axioms Reservations.Selection.System.Transfer.Isolated.not_mark
