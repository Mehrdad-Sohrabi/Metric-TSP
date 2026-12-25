import Reservations.DonorAdvanceSkyGrid

/-! # §13. The lower peer pays the first active triple

A unique residual pays from the existing ordinary rebate. For a
doubled residual the same cells enter the request at the particular
lower singleton, regardless of the other representation.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.UpperPanel.Sky
open Finset Parity Classical LocalBits FixedShares FixedShares.PortLaw
  DonorTickets DonorGeometry SharedBits PartnerCharge
open Cover.CycleTree (Represents)
set_option maxHeartbeats 6500000
set_option maxRecDepth 18500
set_option linter.unusedSectionVars false
variable {I J A V : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j k i : J} {b : Bool} {Z : D.Family}
    {p : D.SinglePair j} {q : D.SinglePair k} {x : Mask A} {s : J → Bool}
    {P : ResidualPair D (row q)} {t : Option Shape} {raw : J → ℕ}
    (reg : D.Regular) (hh : D.Distinct)
open LowerPanel.Joint (call askDown primaryPanel)
open Adaptive.Model (AtLower)
variable {B : ResidualPair D (row p)}

def toll (Z : D.Family) (p : D.SinglePair j) (q : D.SinglePair k) (i : J) (b : Bool) :
    SharedBits.Event J A := fun x s =>
  live Z j k i b x s ∧ x (D.mark q.k) = 0 ∧ x (D.mark q.i) = 0 ∧
    decide (s q.k = q.c) ≠ decide (s q.i = q.b) ∧ (s q.k = q.c ∨ x (D.mark p.i) ≠ 0)

variable (a : Adj Z j k) (hp : Z j = .single p) (hq : Z k = .single q)
    (e : Edge p q i b) (o : PortLaw.Ordinary p q i)
    (rp : D.Represented (row p)) (lo : low p) (g : Good q)

include reg hh hp hq e o g
include rp in
theorem single_toll (one : ¬twice D (row p)) (raw : J → ℕ) :
    ticks D (toll Z p q i b) ≤ Adaptive.Model.cost Z raw j k := by
  apply le_trans _ (Adaptive.Model.ticket_le ..)
  apply ticks_mono
  rintro x s ⟨ev,z,d,ne,pos⟩
  have tri : Isolated.activeTriple p q.i i q.b b x s := by
    refine ⟨by rw [e.same]; exact z,d,ev.2.1.2.2.2.1,?_⟩
    rw [evenSigns,e.same,e.opposite,Bool.not_not,decide_eq_true ev.2.1.2.2.2.2.2]
    generalize decide (s q.k = q.c) = y at ne ⊢
    generalize decide (s q.i = q.b) = w at ne ⊢
    cases y <;> cases w <;> first | contradiction | decide
  by_contra off
  have other : ¬HighRebate.omitted Z k j x s := by
    intro u
    obtain ⟨v,hv,h⟩ := HighRebate.eligible u
    obtain rfl := Profile.single.inj (hq.symm.trans hv)
    exact h.2.1 g.2.1
  rcases HighRebate.locate reg hh hp hq e o rp (.inr g.2.1) ⟨ev,off,other⟩ tri with v|v
  · rcases v.2 with t|t
    · exact one t
    exact (show D.ht q.i < D.height (D.mark q.k) from t.2.2.1.1).ne' g.1
  rcases pos with r|r
  · exact off (.inl ⟨p,q,i,b,hp,hq,RSingle.eligible reg hh e o one rp,o,ev,tri,.inl (by
      rw [e.same,e.opposite,r]
      cases q.c <;> decide)⟩)
  exact r v.1.2.1

omit reg hh hq o g in
include a in
theorem lower_request (pos : AtLower B q i b) (v : toll Z p q i b x s) :
    call Z B (singletonRow D j k) x s := by
  obtain ⟨ev,m,d,ne,extra⟩ := v
  have E := ev.2.1
  have act := E.1
  rw [p.pair,map_add] at act
  have top : x (D.value p.k p.c) = x (D.value p.i p.b) :=
    add_left_cancel (act.trans (double_zero _).symm)
  have eq : x (D.value q.i q.b) = x (D.value p.i p.b) := by
    have h := congrArg x e.left
    rw [row,map_add,map_add,e.same,m,zero_add,E.2.2.2.2.1,add_zero] at h
    exact h.symm
  have y : x (D.value B.z B.f) = 0 := by
    rw [←pos.up,B.owner,map_add,pos.lower,pos.flag,E.2.2.2.2.1,zero_add] at d
    exact d
  have left := Adaptive.inactive (p:=p) E.1 (by rw [←hp];exact fun h => ev.2.2.1 (.inl h))
  rw [e.same,e.opposite,flip_flag,m] at left
  refine ⟨⟨top,?_,?_⟩,E.1,fun h => ev.2.2.1 (.inl h),
    fun h => ev.2.2.1 (.inr (.inr ⟨a.facts.1.1,h⟩)),by rw [pos.up,d],.inr (.inl ?_)⟩
  · change x (D.value B.k B.d) = _ + x (D.value B.t B.e)
    rw [pos.up,pos.sign,pos.lower,pos.flag,E.2.2.2.2.1,add_zero,eq]
  · unfold LowerPanel.hit
    apply ite_eq_left
    change LowerPanel.pass _ _ (x (D.value B.t B.e)) (x (D.mark B.t)) (x (D.value B.z B.f)) _
      (decide (s p.k = p.c)) _ (decide (s B.k = B.d)) (decide (s B.t = B.e)) _ = true
    rw [pos.up,pos.sign,pos.lower,pos.flag,E.2.2.2.2.1,E.2.2.2.1,decide_eq_true E.2.2.2.2.2,
      e.same,e.opposite,flip_flag,y]
    exact peer_first _ _ _ _ _ _ _ left ne (by simpa using extra)
  unfold askDown
  rw [pos.up,pos.sign,pos.lower,pos.flag,e.label,e.same,e.opposite]
  refine ⟨E.2.2.2.2.1,E.2.2.2.1,E.2.2.2.2.2,?_,rfl⟩
  have h : decide (s q.i = q.b) = decide (s q.k = !q.c) := by
    rw [flip_flag]
    generalize decide (s q.k = q.c) = u at ne ⊢
    generalize decide (s q.i = q.b) = w at ne ⊢
    cases u <;> cases w <;> first | contradiction | rfl
  exact ⟨fun y => of_decide_eq_true (h.symm.trans (decide_eq_true y)),
    fun y => of_decide_eq_true (h.trans (decide_eq_true y))⟩

end Reservations.Selection.System.Transfer.UpperPanel.Sky
#print axioms Reservations.Selection.System.Transfer.UpperPanel.Sky.lower_request
