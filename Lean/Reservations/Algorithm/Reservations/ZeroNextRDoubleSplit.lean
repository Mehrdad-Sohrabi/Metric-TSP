import Reservations.ZeroNextRDoubleCount
/-! # §13. Exact isolation of the omitted R incidences -/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw.RDouble
open Finset Parity Classical LocalBits DonorTickets DonorGeometry UpperPanel OneHigh OneLow
  RSingle SharedBits PartnerCharge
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

variable {up : Bool} (al : Aligned B q i b up)

def revived (Z : D.Family) (p : D.SinglePair j) (q : D.SinglePair k) (i : J) (b : Bool) :
    SharedBits.Event J A := fun x s =>
  live Z j k i b x s ∧ (Isolated.activeTriple p q.i i q.b b x s ∨
    Isolated.activeTriple q p.i i p.b b x s)

def removed (Z : D.Family) (B : RowPair D (row p)) (up : Bool) (k i : J) (b : Bool) :
    SharedBits.Event J A := fun x s =>
  panel B up x s ∧ ¬live Z j k i b x s

theorem projected (al : Aligned B q i b up) (a : panel B up x s) :
    both (x (D.value p.i p.b)) (x (D.mark p.i)) (x (D.value q.i q.b)) (x (D.mark q.i))
      (decide (s p.k = p.c)) (decide (s p.i = p.b)) (decide (s q.i = q.b)) = true := by
  have test := a.2
  cases up
  · obtain ⟨hu,ha,ht,hb⟩ := al
    simp only [grid,Bool.false_eq_true,↓reduceIte] at test
    split at test
    next h =>
      rw [←hu,←ha]
      exact h.2.2.2
    contradiction
  obtain ⟨hu,ha,ht,hb⟩ := al
  simp only [grid,↓reduceIte] at test
  split at test
  next h =>
    rw [←ht,←hb]
    exact h.2.2.2
  contradiction

theorem quiet (e : Edge p q i b) (sign : D.PositiveC x s i b)
    (a : endpoint (x (D.value p.i p.b)) (x (D.mark p.i)) (x (D.value q.i q.b))
      (x (D.mark q.i)) (decide (s p.k = p.c)) (decide (s p.i = p.b))
      (decide (s q.i = q.b)) = true) :
    ¬ Isolated.activeTriple p q.i i q.b b x s := by
  intro tri
  have n := e.left
  rw [row] at n
  have r := congrArg x (cancel_right n.symm).symm
  rw [map_add,map_add,sign.2.1,add_zero,add_comm] at r
  have g := tri.2.2.2
  rw [evenSigns,flip_flag,decide_eq_true sign.2.2] at g
  have y : decide (s p.k = p.c) = decide (s q.i = q.b) := by
    cases h : decide (s p.k = p.c) <;> cases z : decide (s q.i = q.b) <;>
      rw [h,z] at g <;> first | rfl | exact ((by decide : ¬Even _) g).elim
  simp [endpoint,←r,tri.1,tri.2.1,y] at a

include hp hq e al
theorem left (a : event Z p q i b x s) : panel B up x s :=
  ⟨RSingle.top a,grid_detect hp hq e al a⟩

omit hp hq in
theorem right (a : panel B up x s) (l : live Z j k i b x s) : event Z p q i b x s := by
  obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp (projected al a)
  rw [e.same,e.opposite,flip_flag,Bool.not_not] at v
  exact ⟨l,quiet e l.2.1.2.2.2 u,quiet e.flip l.2.1.2.2.2 v⟩

theorem split :
    ticks D (live Z j k i b) + ticks D (removed Z B up k i b) =
    ticks D (panel B up) + ticks D (revived Z p q i b) := by
  unfold ticks
  rw [←mul_add,←mul_add,←D.mean_add,←D.mean_add]
  congr 1
  apply congrArg D.mean
  funext x s
  by_cases l : live Z j k i b x s
  · by_cases a : panel B up x s
    · have u := right e al a l
      simp [ind,removed,revived,a,l,u.2.1,u.2.2]
    have active : Isolated.activeTriple p q.i i q.b b x s ∨
        Isolated.activeTriple q p.i i p.b b x s := by
      by_contra! h
      exact a (left hp hq e al ⟨l,h⟩)
    simp only [ind,removed,revived,a,l,active,ite_true,and_true,false_and,ite_false,add_zero,zero_add]
  simp [ind,removed,revived,l]

end Reservations.Selection.System.Transfer.FixedShares.PortLaw.RDouble
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.RDouble.split
