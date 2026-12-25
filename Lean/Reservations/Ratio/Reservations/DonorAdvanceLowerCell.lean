import Reservations.DonorAdvanceLowerGrid
import Reservations.DonorAdvanceIncidence
import Reservations.DonorAdvanceCross

/-! # §13. Physical mixed incidences enter the lower panel at a unique high peer -/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw.Adaptive.Model
open Finset Parity Classical LocalBits DonorTickets DonorGeometry SharedBits PartnerCharge
open LowerPanel LowerPanel.Joint UpperPanel
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k i : J} {b : Bool}
    {p : D.SinglePair j} {q : D.SinglePair k} {l : Layout}
    {P : ResidualPair D (row p)} {x : Mask A} {s : J → Bool}
    (reg : D.Regular) (hh : D.Distinct)

structure AtLower (P : ResidualPair D (row p)) (q : D.SinglePair k) (i : J) (b : Bool) : Prop where
  up : P.k = q.i
  sign : P.d = q.b
  lower : P.t = i
  flag : P.e = b

def downPanel (P : ResidualPair D (row p)) (u : F) := panel P (downCharge u) (fun _ _ => u)

variable (a : Adj Z j k) (hp : Z j = .single p) (hq : Z k = .single q)
    (e : Edge p q i b) (o : Ordinary p q i) (one : ¬twice D (row q))
    (rq : D.Represented (row q)) (hi : high q) (pos : AtLower P q i b)
    (ev : remainder Z (HighRebate.omitted Z) j k i b x s)

include reg hh hp hq e o one rq hi ev in
private theorem no_cost (m : x (D.mark p.k) = 0) (d : x (D.mark p.i) = 0)
    (ne : decide (s p.k = p.c) ≠ decide (s p.i = p.b))
    (extra : s p.k = p.c ∨ x (D.mark q.i) ≠ 0) : False := by
  have ok := RSingle.eligible reg hh e.flip o.flip one rq
  apply ev.2.2
  left
  refine ⟨q,p,i,b,hq,hp,ok,o.flip,ev.1.swap,
    ⟨by rw [←e.same];exact m,d,ev.1.2.1.2.2.2.1,?_⟩,?_⟩
  · rw [evenSigns,←e.same,←e.opposite,decide_eq_true ev.1.2.1.2.2.2.2.2]
    generalize decide (s p.k = p.c) = y at ne ⊢
    generalize decide (s p.i = p.b) = z at ne ⊢
    cases y <;> cases z <;> first | contradiction | decide
  rcases extra with h|h
  · left
    rw [←e.same,e.flip.opposite,h]
    cases p.c <;> decide
  exact .inr ⟨h,.inl hi⟩

include reg hh a hp hq e o one rq hi pos ev in
theorem down_mem : call Z P (singletonRow D j k) x s ∨
    downPanel P (x (D.value P.k P.d)) x s := by
  have E := ev.1.2.1
  have act := E.1
  rw [p.pair,map_add] at act
  have top : x (D.value p.k p.c) = x (D.value p.i p.b) :=
    add_left_cancel (act.trans (double_zero _).symm)
  have own := congrArg x P.owner
  rw [pos.up,pos.lower,pos.flag,map_add,E.2.2.2.2.1,zero_add] at own
  have n := e.left
  rw [row] at n
  have m := congrArg x (cancel_right n.symm).symm
  change x (D.mark p.k) = _ at m
  rw [map_add,map_add,E.2.2.2.2.1,add_zero,add_comm] at m
  have left := Adaptive.inactive (p:=p) E.1 (by rw [←hp]; exact fun h => ev.1.2.2.1 (.inl h))
  have right := Adaptive.inactive (p:=q) E.2.1 (by rw [←hq]; exact fun h => ev.1.2.2.2 (.inl h))
  rw [m] at left
  rw [←e.same,e.flip.opposite,flip_flag,m,own] at right
  by_cases t : primaryPanel P x s
  · left
    have zero := t.2.1
    change x (D.value P.k P.d) = x (D.value p.i p.b) + x (D.value P.t P.e) at zero
    rw [pos.up,pos.sign,pos.lower,pos.flag,E.2.2.2.2.1,add_zero] at zero
    have u := t.2.2
    unfold hit at u
    split at u
    swap
    · contradiction
    next ok =>
      change pass _ _ (x (D.value P.t P.e)) (x (D.mark P.t)) _ _
        (decide (s p.k = p.c)) (decide (s p.i = p.b)) (decide (s P.k = P.d))
        (decide (s P.t = P.e)) (decide (s P.z = P.f)) = true at ok
      rw [pos.up,pos.sign,pos.lower,pos.flag,E.2.2.2.2.1,E.2.2.2.1,
        decide_eq_true E.2.2.2.2.2] at ok
      rw [zero,double_zero] at right
      obtain ⟨f,w⟩ := active_lower _ _ _ _ _ _ _ _ ok right
      refine ⟨t,E.1,fun h => ev.1.2.2.1 (.inl h),
        fun h => ev.1.2.2.1 (.inr (.inr ⟨a.facts.1.1,h⟩)),?_,.inr (.inl ?_)⟩
      · rw [pos.up,own]
        exact f
      unfold askDown
      rw [pos.up,pos.sign,pos.lower,pos.flag,e.label]
      exact ⟨E.2.2.2.2.1,E.2.2.2.1,E.2.2.2.2.2,by simpa using w,rfl⟩
  right
  refine ⟨top,rfl,?_⟩
  unfold downCharge
  apply ite_eq_left
  change downGate (x (D.value P.k P.d)) _ _ (x (D.value P.t P.e)) (x (D.mark P.t)) _ _
    (decide (s p.k = p.c)) (decide (s p.i = p.b)) (decide (s P.k = P.d))
    (decide (s P.t = P.e)) (decide (s P.z = P.f)) = true
  rw [pos.up,pos.sign,pos.lower,pos.flag]
  simp only [downGate,Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨decide_eq_true E.2.2.2.2.1,decide_eq_true E.2.2.2.1⟩,
    decide_eq_true E.2.2.2.2.2⟩,bool_neg left⟩,bool_neg right⟩,?_⟩,?_⟩
  · apply bool_neg
    intro h
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,bne_iff_ne] at h
    obtain ⟨⟨⟨z,d⟩,ne⟩,ext⟩ := h
    exact no_cost reg hh hp hq e o one rq hi ev (m.trans z) d ne
      (by rw [own]; exact ext)
  apply bool_neg
  intro h
  obtain ⟨z,hit⟩ := Bool.and_eq_true_iff.mp h
  apply t
  refine ⟨top,?_,?_⟩
  · change x (D.value P.k P.d) = x (D.value p.i p.b) + x (D.value P.t P.e)
    rw [pos.up,pos.sign,pos.lower,pos.flag,E.2.2.2.2.1,add_zero]
    exact (add_left_cancel ((of_decide_eq_true z).trans (double_zero _).symm))
  unfold LowerPanel.hit
  apply ite_eq_left
  change pass _ _ (x (D.value P.t P.e)) (x (D.mark P.t)) _ _
    (decide (s p.k = p.c)) (decide (s p.i = p.b)) (decide (s P.k = P.d))
    (decide (s P.t = P.e)) (decide (s P.z = P.f)) = true
  rw [pos.up,pos.sign,pos.lower,pos.flag]
  exact hit

end Reservations.Selection.System.Transfer.FixedShares.PortLaw.Adaptive.Model
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.Adaptive.Model.down_mem
