import Reservations.DonorAdvanceSkyBill
import Reservations.DonorAdvanceSkyToll
import Reservations.DonorAdvanceSkyPlane

/-! # §13. Read a live high incidence on its actual five rows -/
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
open LowerPanel.Joint (askUp askDown)

def inc (P : ResidualPair D (row q)) (t : Option Shape) (up : Bool) (u : F) :=
  panel P (charge (certifiedAt t) up u) (fun _ => u)

theorem mark (P : ResidualPair D (row q)) (x : Mask A) :
    x (D.mark q.k) = x (D.value q.i q.b) + res (observe P.rows x) := by
  rw [←observed_res,row,map_add,add_comm,add_assoc,double_zero,add_zero]

theorem seen (P : ResidualPair D (row q)) (t : Option Shape) (x : Mask A) (s : J → Bool) :
    paid P t x s ↔
      x (D.value q.k q.c) = x (D.value q.i q.b) ∧ x (D.mark q.k) = 0 ∧
      occurs P (certifiedAt t) false true x s = true := by
  rw [mark P]
  have eq : x (D.value q.i q.b) + res (observe P.rows x) = 0 ↔
      x (D.value q.i q.b) = res (observe P.rows x) := by
    exact ⟨fun h => add_right_cancel (h.trans (double_zero _).symm),fun h => by rw [h,double_zero]⟩
  rw [eq]
  constructor
  · rintro ⟨v,w,u⟩
    refine ⟨v.trans w.symm,w,?_⟩
    unfold hits at u
    split at u
    · assumption
    contradiction
  rintro ⟨v,w,u⟩
  exact ⟨v.trans w,w,ite_eq_left u⟩

variable {up : Bool} (a : Adj Z j k) (hp : Z j = .single p) (hq : Z k = .single q)
    (e : Edge p q i b) (pos : At P p i b up)
    (ev : live Z j k i b x s)

include ev in
theorem top : x (D.value q.k q.c) = x (D.value q.i q.b) := by
  have h := ev.2.1.2.1
  rw [q.pair,map_add] at h
  exact add_left_cancel (h.trans (double_zero _).symm)

include hp e pos ev
include a in
theorem asked (yes : paid P t x s) : request Z P t (singletonRow D k j) x s := by
  have E := ev.2.1
  refine ⟨yes,E.2.1,fun h => ev.2.2.2 (.inl h),
    fun h => ev.2.2.2 (.inr (.inr ⟨a.symm.facts.1.1,h⟩)),?_⟩
  cases up
  swap
  · change Adaptive.FirstAt P p i b at pos
    refine ⟨by rw [pos.up];exact E.2.2.2.1,.inl ?_⟩
    unfold askUp
    rw [pos.up,pos.sign,E.2.2.2.2.2,e.flip.label]
    exact ⟨E.2.2.2.2.1,rfl⟩
  change Adaptive.Model.AtLower P p i b at pos
  have seen := (seen P t x s).mp yes
  have h := seen.2.2
  have m := seen.2.1
  have r := Adaptive.inactive (p:=p) E.1 (by rw [←hp];exact fun h => ev.2.2.1 (.inl h))
  rw [e.same,e.opposite,flip_flag,m,←pos.up,←pos.sign,P.owner,map_add,
    pos.lower,pos.flag,E.2.2.2.2.1,zero_add] at r
  rw [occurs,pos.up,pos.sign,pos.lower,pos.flag,E.2.2.2.1,E.2.2.2.2.1,
    decide_eq_true E.2.2.2.2.2] at h
  rw [pos.up,pos.sign] at r
  obtain ⟨zero,sign⟩ := down_live _ _ _ _ _ _ _ _ _ h r
  refine ⟨by rw [P.owner,map_add,pos.lower,pos.flag,E.2.2.2.2.1,zero_add,zero],.inr (.inl ?_)⟩
  unfold askDown
  rw [pos.up,pos.sign,pos.lower,pos.flag,e.flip.label]
  exact ⟨E.2.2.2.2.1,E.2.2.2.1,E.2.2.2.2.2,by simpa using sign,rfl⟩

include hq
theorem due (no : ¬toll Z p q i b x s) (out : ¬paid P t x s) :
    inc P t up (x (D.value q.i q.b)) x s := by
  have E := ev.2.1
  have upper := top (q:=q) ev
  have left := Adaptive.inactive (p:=q) E.2.1 (by rw [←hq];exact fun h => ev.2.2.2 (.inl h))
  have right := Adaptive.inactive (p:=p) E.1 (by rw [←hp];exact fun h => ev.2.2.1 (.inl h))
  rw [e.same,e.opposite,flip_flag] at right
  have scr : screen (x (D.value q.i q.b)) (x (D.mark q.i))
      (x (D.value p.i p.b)) (x (D.mark p.i)) (x (D.mark q.k))
      (decide (s q.k = q.c)) (decide (s q.i = q.b)) (decide (s p.i = p.b)) = true := by
    simp only [screen,Bool.and_eq_true]
    refine ⟨⟨bool_neg left,bool_neg right⟩,bool_neg ?_⟩
    intro u
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,bne_iff_ne] at u
    exact no ⟨ev,u.1.1.1,u.1.1.2,u.1.2,u.2⟩
  refine ⟨upper,rfl,?_⟩
  unfold charge
  apply ite_eq_left
  rw [←mark P,Bool.and_eq_true]
  refine ⟨?_,bool_neg ?_⟩
  · cases up
    · change Adaptive.Model.AtLower P p i b at pos
      change (decide (x (D.value P.t P.e) = 0) && decide (x (D.mark P.t) = 0) &&
        decide (s P.t = P.e) && screen _ _ (x (D.value P.k P.d))
          (x (D.value P.t P.e) + x (D.value P.z P.f)) _ _ _ (decide (s P.k = P.d))) = true
      rw [←map_add,←P.owner,pos.up,pos.sign,pos.lower,pos.flag,
        decide_eq_true E.2.2.2.2.1,decide_eq_true E.2.2.2.1,decide_eq_true E.2.2.2.2.2]
      simp only [Bool.true_and]
      exact scr
    change Adaptive.FirstAt P p i b at pos
    change (decide (x (D.value P.k P.d) = 0) &&
      decide (x (D.value P.t P.e) + x (D.value P.z P.f) = 0) &&
      decide (s P.k = P.d) && screen _ _ (x (D.value P.t P.e))
        (x (D.mark P.t)) _ _ _ (decide (s P.t = P.e))) = true
    rw [←map_add,←P.owner,pos.up,pos.sign,pos.lower,pos.flag,
      decide_eq_true E.2.2.2.2.1,decide_eq_true E.2.2.2.1,decide_eq_true E.2.2.2.2.2]
    simp only [Bool.true_and]
    exact scr
  intro v
  obtain ⟨z,h⟩ := Bool.and_eq_true_iff.mp v
  exact out ((seen P t x s).mpr ⟨upper,of_decide_eq_true z,h⟩)

end Reservations.Selection.System.Transfer.UpperPanel.Sky
#print axioms Reservations.Selection.System.Transfer.UpperPanel.Sky.due
