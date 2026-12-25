import Reservations.ZeroNextRProfile
/-! # §13. Relation transport between the two local bases at one R incidence -/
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

def turn (up : Bool) (w : Bits) := if up then switch w else w

theorem turn_twice (up : Bool) (v : Bits) : turn up (turn up v) = v := by
  funext i
  cases up <;> fin_cases i <;> rfl

theorem pair_switch (D : System I J A) (a c : J) (d f : Bool) (w : Bits) :
    combination (D.pairRows a c d f) w = combination (D.pairRows c a f d) (switch w) := by
  simp [switch,pairRows,combination,Fin.sum_univ_succ]
  change w 0 • D.value a d + (w 1 • D.mark a + (w 2 • D.value c f + w 3 • D.mark c)) =
    w 2 • D.value c f + (w 3 • D.mark c + (w 0 • D.value a d + w 1 • D.mark a))
  ac_rfl

def Identifies (D : System I J A) (X : Fin 4 → A) (v : A) (w : Bits) : Prop :=
  (D.Fresh (adjoin v X) ∧ w = LowerOne.Form.free.bits) ∨ v = combination X w

theorem incompatible {X : Fin 4 → A} {v : A} {w : Bits}
    (fr : D.Fresh (adjoin v X)) (eq : v = combination X w) : False := by
  let y : Option (Fin 4) → F := fun i => i.elim 1 w
  have zero : combination (adjoin v X) y = 0 := by
    change (∑ i,y i • adjoin v X i) = 0
    rw [Fintype.sum_option]
    change 1 • v + combination X w = 0
    rw [one_smul,←eq,double_zero]
  have f : y = 0 := fr.inj (zero.trans (map_zero _).symm)
  exact one_ne_zero (congrFun f none)

theorem same_relation {X Y : Fin 4 → A} {v : A} {u w : Bits} {up : Bool}
    (fr : D.Fresh X) (a : Identifies D X v u) (b : Identifies D Y v w)
    (rel : ∀ z : Bits, combination X z = combination Y (turn up z)) : w = turn up u := by
  have rev : combination X (turn up w) = combination Y w := by rw [rel,turn_twice]
  rcases a with ⟨fa,rfl⟩|ha <;> rcases b with ⟨fb,rfl⟩|hb
  · cases up <;> rfl
  · exact (incompatible fa (hb.trans rev.symm)).elim
  · exact (incompatible fb (ha.trans (rel _))).elim
  have eq := fr.inj (ha.symm.trans (hb.trans rev.symm))
  rw [eq,turn_twice]

theorem from_low {r : LowerOne.Form} (a : r.fits B) :
    Identifies D (OneLow.basis B) (D.mark B.u) r.bits := by
  unfold LowerOne.Form.fits at a
  split at a
  next eq => subst r; exact .inl ⟨a,rfl⟩
  exact .inr a

theorem from_high {r : HighExact.Form} (a : r.fits B) :
    Identifies D (OneHigh.rows B) (D.mark p.i) r.bits := by
  unfold HighExact.Form.fits at a
  split at a
  next eq => subst r; exact .inl ⟨a,rfl⟩
  exact .inr a

include reg hh hp hq e
theorem count {r : LowerOne.Form} {up : Bool}
    (lt : D.ht p.i < D.ht B.u) (no : ¬paired p)
    (a : r.fits B) (al : Aligned B q i b up) :
    ticks D (event Z p q i b) ≤ (charge r up : ℝ) := by
  unfold LowerOne.Form.fits at a
  split at a
  next eq =>
    subst r
    rw [←free up]
    exact counted reg hh hp hq e al lt no a (by
      rintro (_|i)
      · exact D.mark_lower _
      exact OneLow.basis_low B lt i)
      (fun v => v ∘ some) (fun v => v none) (fun _ => rfl) (fun _ => rfl) 16 (by norm_num)
  next ne =>
    rw [←dep r up ne]
    exact counted reg hh hp hq e al lt no (OneLow.basis_indep B hh lt no)
      (OneLow.basis_low B lt) id (lin (r.bits 0) (r.bits 1) (r.bits 2) (r.bits 3))
      (fun _ => rfl) (fun x => by rw [a,OneLow.two_planes]) 32 (by norm_num)

end Reservations.Selection.System.Transfer.FixedShares.PortLaw.RSingle
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.RSingle.count
