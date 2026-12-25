import Reservations.TransferJointBits

/-!
# Geometry of two represented donors at one mark top

The two representations must use opposite slots. In particular
neither can be double. The three lower slots are distinct, though
a pair of them may have the same owner.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.Joint
open Finset Parity LocalBits Classical
set_option maxHeartbeats 1300000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {j k i M : J} {b : Bool}

structure Frame (q : D.SinglePair j) where
  p : D.SinglePair q.k
  r : D.SinglePair q.i
  M : J
  d : Bool
  eq : D.mark q.k + D.mark q.i = D.value M d
  same : r.k = p.k
  other : r.c = !p.c
  short : D.ht M < D.ht p.k

theorem opposed (hh : D.Distinct) (e : D.mark k + D.mark i = D.value M b)
    {p r u v : J} {c d a f : Bool} (top : p = r)
    (h : D.mark k = D.value p c + D.value u a)
    (t : D.mark i = D.value r d + D.value v f) : d = !c := by
  subst r
  by_cases eq : d = c
  · subst d
    have bad : D.value u a + D.value v f = D.value M b := by
      rw [← e,h,t,add_add_add_comm,double_zero,zero_add]
    exact (slot_add_slot_ne hh _ _ _ _ _ _ bad).elim
  exact bool_neP eq

theorem single_of_shared (hh : D.Distinct) (Z : D.Family)
    (e : D.mark k + D.mark i = D.value M b)
    (tk : D.Top (D.height (D.mark k)) (D.mark i))
    (rep : D.Represented (D.mark k)) (peer : D.Represented (D.mark i))
    (reg : D.Regular) :
    ∃ p : D.SinglePair k, Z k = .single p := by
  cases hz : Z k with
  | empty no => exact (no rep).elim
  | single p => exact ⟨p,rfl⟩
  | double P =>
    obtain ⟨u,v,c,f,lt,eq⟩ := peer
    have a := D.unique_top (D.repr_top _ _ lt eq) tk
    have h := D.inj ((D.unique_top (D.repr_top _ _ P.lt P.left)
      (D.height_top reg (hh.nz _))).trans a.symm)
    obtain ⟨l,d,_,li⟩ := P.rep_any c
    have t := opposed hh e h li eq
    cases c <;> contradiction

variable {q : D.SinglePair j}
theorem frame (reg : D.Regular) (hh : D.Distinct) (Z : D.Family) (pe : paired q)
    (tie : level D q.k = level D q.i) (rep : D.Represented (D.mark q.k))
    (peer : D.Represented (D.mark q.i)) :
    ∃ F₀ : Frame q, Z q.k = .single F₀.p ∧ Z q.i = .single F₀.r := by
  obtain ⟨M,d,e⟩ := pe
  have ti := D.height_top reg (hh.nz q.i)
  have tk := D.height_top reg (hh.nz q.k)
  unfold level at tie
  obtain ⟨p,hp⟩ := single_of_shared hh Z e (tie.symm ▸ ti) rep peer reg
  obtain ⟨r,hr⟩ := single_of_shared hh Z ((add_comm _ _).trans e) (tie ▸ tk) peer rep reg
  have a := p.pair.trans (add_comm _ _)
  have f := r.pair.trans (add_comm _ _)
  have u := D.unique_top (D.repr_top _ _ p.earlier a) tk
  have v := D.unique_top (D.repr_top _ _ r.earlier f) ti
  have same := D.inj (u.trans (tie.trans v.symm))
  have other := opposed hh e same a f
  have em : D.mark q.k = D.mark q.i + D.value M d :=
    (cancel_right e.symm).symm.trans (add_comm _ _)
  have low := (shared_below reg hh em tie.symm).trans_eq u.symm
  exact ⟨⟨p,r,M,d,e,same.symm,other,low⟩,hp,hr⟩

namespace Frame
variable (g : Frame q)

def c := D.value g.p.i g.p.b
def z := D.value g.r.i g.r.b
def v := D.value g.M g.d
def H := D.mark g.p.i
def K := D.mark g.r.i
def T := D.mark g.M

def pattern : Pattern :=
  if g.p.i = g.r.i then .cz else if g.M = g.p.i then .bc
    else if g.M = g.r.i then .bz else .apart

theorem sum : D.mark g.p.k = g.c + g.z + g.v := by
  unfold c z v
  rw [← g.eq,g.p.pair,g.r.pair,g.same,g.other,← D.partner g.p.k g.p.c]
  rw [add_add_add_comm (D.value g.p.i g.p.b) (D.value g.p.k g.p.c)]
  simp only [← add_assoc,double_zero,zero_add]

theorem left : D.Top (D.ht g.p.k) (D.mark q.k) :=
  D.repr_top _ _ g.p.earlier (g.p.pair.trans (add_comm _ _))

theorem right : D.Top (D.ht g.p.k) (D.mark q.i) :=
  g.same ▸ D.repr_top _ _ g.r.earlier (g.r.pair.trans (add_comm _ _))

theorem rz : D.ht g.r.i < D.ht g.p.k := g.r.earlier.trans_eq (congrArg D.ht g.same)

theorem lo : D.ht g.p.k < D.ht q.i := D.lower_top g.right (D.mark_lower _)

variable (hh : D.Distinct)
include hh

theorem cz : g.c ≠ g.z := by
  intro eq
  have h := g.sum
  rw [eq,double_zero,zero_add] at h
  exact hh.sep _ _ _ h

theorem cv : g.c ≠ g.v := by
  intro eq
  have h := g.sum
  rw [eq,add_comm g.v,add_assoc,double_zero,add_zero] at h
  exact hh.sep _ _ _ h

theorem zv : g.z ≠ g.v := by
  intro eq
  have h := g.sum
  rw [eq,add_assoc,double_zero,add_zero] at h
  exact hh.sep _ _ _ h

theorem cPartners (eq : g.p.i = g.r.i) : g.p.b = !g.r.b := by
  have ne : g.p.b ≠ g.r.b := fun h => g.cz hh (by rw [c,z,eq,h])
  exact bool_neP ne

theorem same_cz (eq : g.p.i = g.r.i) : g.H = g.c + g.z := by
  rw [H,c,z,← eq,← D.partner g.p.i g.p.b,g.cPartners hh eq,Bool.not_not]

theorem same_bc (eq : g.M = g.p.i) : g.H = g.c + g.v := by
  have ne : g.d ≠ g.p.b := fun h => g.cv hh (by rw [c,v,eq,h])
  rw [H,c,v,eq,bool_neP ne,D.partner]

theorem same_bz (eq : g.M = g.r.i) : g.K = g.z + g.v := by
  have ne : g.d ≠ g.r.b := fun h => g.zv hh (by rw [z,v,eq,h])
  rw [K,z,v,eq,bool_neP ne,D.partner]

end Frame
end Reservations.Selection.System.Transfer.Joint
#print axioms Reservations.Selection.System.Transfer.Joint.frame
