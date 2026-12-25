import Reservations.DonorAdvanceReverse
import Reservations.DonorAdvanceMateGrid
import Reservations.DonorAdvanceRebate

/-! # §13. Competing upper and lower reservations

If two different neighbors ask for the same primary cell, one asks
at the upper index and the other at a lower index. On this crossing
the owner's first lower slot is inactive. A mark representing the
residual would itself force a strict payment at the owner.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.LowerPanel.Joint
open Finset Parity Classical LocalBits UpperPanel FixedShares DonorTickets SharedBits
open FixedShares.PortLaw DonorGeometry
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j k m : J} {p : D.SinglePair j} {Z : D.Family}
    {P : ResidualPair D (row p)} {x : Mask A} {s : J → Bool}
    (reg : D.Regular) (hh : D.Distinct)

def askUp (P : ResidualPair D (row p)) (v : A) (x : Mask A) (s : J → Bool) :=
  x (D.value P.k P.d) = 0 ∧ v = D.value P.k (s P.k)

def askDown (P : ResidualPair D (row p)) (v : A) (x : Mask A) (s : J → Bool) :=
  x (D.value P.t P.e) = 0 ∧ x (D.mark P.t) = 0 ∧ s P.t = P.e ∧
  (s P.k = P.d ↔ s p.k = p.c) ∧ v = D.value P.t P.e

def call (Z : D.Family) (P : ResidualPair D (row p)) (v : A) (x : Mask A) (s : J → Bool) :=
  primaryPanel P x s ∧ x (D.mark j) = 0 ∧ ¬(Z j).protectedAt x s ∧ ¬primary Z j x s ∧
  x (D.mark P.k) = 0 ∧ (askUp P v x s ∨ askDown P v x s ∨ askDown P.swap v x s)

private theorem double_off {r : J} {v : A} (P : ResidualPair D v)
    (mark : D.mark r = v) (hh : D.Distinct) (Z : D.Family)
    (x : Mask A) (s : J → Bool) (left : x (D.value P.k P.d) = 0)
    (right : x (D.value P.t P.e) = 0) (zero : x (D.mark P.t) = 0)
    (act : x (D.mark P.k) = 0) (pos : s P.t = P.e) (neg : s P.k ≠ P.d) :
    ¬(Z r).protectedAt x s := by
  subst v
  cases Z r with
  | empty no => exact (no ⟨_,_,_,_,P.tk,P.left⟩).elim
  | single q => exact (q.single ⟨_,_,_,_,_,_,P.tk,P.zk,P.left,P.right⟩).elim
  | double q =>
    rintro (⟨a,_⟩|⟨_,cover⟩)
    · have h := code_double q
      rcases a with a|a <;> omega
    have f : x (D.value P.z P.f) = 0 := by
      rw [P.owner,map_add,right,zero_add] at act
      exact act
    rcases key_match hh P q x s with eq|eq
    · rw [eq,key_eq,left,right,zero,f,decide_eq_true pos,decide_eq_false neg] at cover
      generalize x (D.mark P.z) = k at cover
      generalize decide (s P.z = P.f) = g at cover
      rcases binary k with rfl|rfl <;> cases g <;> contradiction
    rw [eq,key_eq] at cover
    simp only [ResidualPair.swap,←D.mark_partner P.k P.d,map_add,act,add_zero,left,right,zero,f] at cover
    change Signed.Table.doubleCovered (fourKey 0 0 (x (D.mark P.z)) 0 0 (decide (s P.k = !P.d))
      (decide (s P.z = P.f)) (decide (s P.t = P.e))) = true at cover
    rw [decide_eq_true (bool_neP neg),decide_eq_true pos] at cover
    generalize x (D.mark P.z) = k at cover
    generalize decide (s P.z = P.f) = g at cover
    rcases binary k with rfl|rfl <;> cases g <;> contradiction

private theorem pass_down (h : primaryPanel P x s)
    (u : x (D.value P.k P.d) = 0) : s p.k ≠ p.c := by
  intro pos
  have hit := h.2.2
  unfold LowerPanel.hit at hit
  split at hit
  swap
  · contradiction
  next accepted =>
    have eq := h.2.1.symm.trans u
    change x (D.value p.i p.b) + x (D.value P.t P.e) = 0 at eq
    change pass _ _ (x (D.value P.t P.e)) _ _ _ (decide (s p.k = p.c)) _ _ _ _ = true at accepted
    simp [pass,pos,eq] at accepted

include reg hh in
private theorem crossed {v : A} (h : primaryPanel P x s)
    (act : x (D.mark j) = 0) (none : ¬(Z j).protectedAt x s) (off : ¬primary Z j x s)
    (zero : x (D.mark P.k) = 0) (up : x (D.value P.k P.d) = 0)
    (down : askDown P v x s) :
    x (D.value p.i p.b) = 0 ∧ ¬∃ r, D.mark r = row p := by
  obtain ⟨c,d,a,e,_⟩ := down
  have neg := pass_down h up
  have t : x (D.value p.i p.b) = 0 := by
    have eq := h.2.1.symm.trans up
    change x (D.value p.i p.b) + x (D.value P.t P.e) = 0 at eq
    rwa [c,add_zero] at eq
  refine ⟨t,?_⟩
  rintro ⟨r,mark⟩
  have unseen := double_off P mark hh Z x s up c d zero a (fun z => neg (e.mp z))
  have nr : ¬reserve Z r x s := by
    rintro ⟨⟨q,hq,_⟩,_⟩
    exact q.single ⟨_,_,_,_,_,_,P.tk,P.zk,mark.trans P.left,mark.trans P.right⟩
  have nu : ¬upfront Z r x s := by
    intro y
    obtain ⟨no,_⟩ := code_zero_empty (Z:=Z) y.1
    exact no ⟨_,_,_,_,P.tk,mark.trans P.left⟩
  have lt : level D r < level D j := by
    have uses : Paths.Uses D p.k j p.c := ⟨_,_,p.earlier,p.pair.trans (add_comm _ _)⟩
    rw [uses.lvl reg hh]
    apply D.lower_top (D.height_top reg (hh.nz r))
    rw [mark]
    exact rowLow p
  have ar : x (D.mark r) = 0 := by rw [mark,P.left,map_add,up,c,add_zero]
  have ak : x (D.mark p.k) = 0 := by rw [mark,row,map_add,t,add_zero] at ar; exact ar
  apply off
  refine ⟨none,.inr ⟨r,p.k,!p.c,lt,⟨act,ar,by rw [mark,slot_translated],ak,?_,?_⟩,
    unseen,.inr ⟨nu,nr⟩⟩⟩
  · rw [←D.mark_partner,map_add,ak,add_zero,h.1,t]
  exact bool_neP neg

include reg hh in
theorem crossing {v w : A} (a : call Z P v x s) (b : call Z P w x s) (ne : v ≠ w) :
    x (D.value p.i p.b) = 0 ∧ ¬∃ r, D.mark r = row p := by
  obtain ⟨t,act,none,off,zero,h⟩ := a
  have one {v w : A} (up : askUp P v x s) (down : askDown P w x s ∨ askDown P.swap w x s) :
      x (D.value p.i p.b) = 0 ∧ ¬∃ r, D.mark r = row p := by
    rcases down with d|d
    · exact crossed reg hh t act none off zero up.1 d
    exact crossed reg hh (swap_primary P zero t) act none off zero
      (by change x (D.value P.k (!P.d)) = 0; rw [←D.mark_partner,map_add,zero,add_zero,up.1]) d
  have clash {v w : A} (d : askDown P v x s) (e : askDown P.swap w x s) : False := by
    have u := d.2.2.2.1
    have y : s P.k = !P.d ↔ s p.k = p.c := e.2.2.2.1
    by_cases f : s P.k = P.d
    · have z := y.mpr (u.mp f)
      rw [f] at z
      exact (show ∀ b : Bool, b ≠ !b by decide) P.d z
    exact f (u.mpr (y.mp (bool_neP f)))
  rcases h with u|d <;> rcases b.2.2.2.2.2 with v|e
  · exact (ne (u.2.trans v.2.symm)).elim
  · exact one u e
  · exact one v d
  rcases d with d|d <;> rcases e with e|e
  · exact (ne (d.2.2.2.2.trans e.2.2.2.2.symm)).elim
  · exact (clash d e).elim
  · exact (clash e d).elim
  exact (ne (d.2.2.2.2.trans e.2.2.2.2.symm)).elim

def liveBill (z : Base) (x d : F) (s : Coins) : ℕ :=
  if z 0 + z 2 = 0 then hit z x d s else 0

def zeroBill (z : Base) (x d : F) (s : Coins) : ℕ :=
  if x = 0 then liveBill z x d s else 0

set_option maxHeartbeats 48000000 in
theorem budget (l : Layout) :
    amount liveBill l + amount zeroBill l ≤ l.style.cap := by
  cases l with
  | independent => decide +kernel
  | marked m => cases m <;> decide +kernel
  | one a b => cases a <;> cases b <;> decide +kernel

end Reservations.Selection.System.Transfer.LowerPanel.Joint
#print axioms Reservations.Selection.System.Transfer.LowerPanel.Joint.budget
