import Reservations.ZeroNextMenuPlus
import Reservations.QSingleUse
/-! # §13. The two ordinary endpoint tests for a positive singleton -/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw.RSingle
open Finset Parity Classical LocalBits DonorTickets DonorGeometry UpperPanel OneHigh OneLow
  LowerOne SharedBits PartnerCharge
set_option maxHeartbeats 5200000
set_option maxRecDepth 25000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k i : J} {b : Bool} {M : J → Menu (A:=A)}
    {p : D.SinglePair j} {q : D.SinglePair k} {B : RowPair D (row p)}
    {x : Mask A} {s : J → Bool}
    (reg : D.Regular) (hh : D.Distinct)
    (adj : Adj Z j k) (hp : Z j = .single p) (hq : Z k = .single q)
    (e : Edge p q i b)

def event (Z : D.Family) (p : D.SinglePair j) (q : D.SinglePair k) (i : J) (b : Bool) :
    SharedBits.Event J A := fun x s =>
  live Z j k i b x s ∧ ¬Isolated.activeTriple p q.i i q.b b x s ∧
    ¬Isolated.activeTriple q p.i i p.b b x s

theorem swap (a : event Z p q i b x s) : event Z q p i b x s :=
  ⟨a.1.swap,a.2.2,a.2.1⟩

def endpoint (u d v f : F) (g a c : Bool) :=
  !strictCover u (u+v) d g a && !(decide (u+v=0) && decide (f=0) && (g == c))

def both (u d v f : F) (g a c : Bool) :=
  endpoint u d v f g a c && endpoint v f u d (!g) c a

theorem top (a : event Z p q i b x s) :
    x (D.value p.k p.c) = x (D.value p.i p.b) := by
  have h := a.1.2.1.1
  rw [p.pair,map_add] at h
  exact add_left_cancel (h.trans (double_zero _).symm)

include hp e in
theorem half (a : event Z p q i b x s) :
    endpoint (x (D.value p.i p.b)) (x (D.mark p.i)) (x (D.value q.i q.b)) (x (D.mark q.i))
      (decide (s p.k = p.c)) (decide (s p.i = p.b)) (decide (s q.i = q.b)) = true := by
  have n := e.left
  rw [row] at n
  have r := congrArg x (cancel_right n.symm).symm
  change x (D.mark p.k) = _ at r
  rw [map_add,map_add,a.1.2.1.2.2.2.2.1,add_zero,add_comm] at r
  unfold endpoint
  rw [←r]
  refine Bool.and_eq_true_iff.mpr ⟨bool_neg (fun t => a.1.2.2.1 (.inl ?_)),bool_neg ?_⟩
  · rw [hp,Profile.protectedAt,cover_as_hundred,single_key]
    unfold symbol
    rw [top a]
    exact (strictCover_iff _ _ _ _ _).mp t
  unfold Ne
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  rintro ⟨⟨g,f⟩,c⟩
  apply a.2.1
  refine ⟨g,f,a.1.2.1.2.2.2.1,?_⟩
  rw [evenSigns,flip_flag,c,a.1.2.1.2.2.2.2.2]
  rw [decide_eq_true (rfl : b = b)]
  cases decide (s q.i = q.b) <;> decide

include hp hq e in
theorem detected (a : event Z p q i b x s) :
    both (x (D.value p.i p.b)) (x (D.mark p.i)) (x (D.value q.i q.b)) (x (D.mark q.i))
      (decide (s p.k = p.c)) (decide (s p.i = p.b)) (decide (s q.i = q.b)) = true := by
  refine Bool.and_eq_true_iff.mpr ⟨half hp e a,?_⟩
  rw [e.same,e.opposite,flip_flag,Bool.not_not]
  exact half hq e.flip (swap a)

end Reservations.Selection.System.Transfer.FixedShares.PortLaw.RSingle
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.RSingle.detected
