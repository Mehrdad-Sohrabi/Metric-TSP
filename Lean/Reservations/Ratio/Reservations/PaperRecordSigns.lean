import Reservations.PaperRecordMass

/-!
# Coupling the two upper triple tests

Flip the two lower witnesses together. Whenever at least one of
the tests is available, one of the paired outcomes pays. If both
are available and their parities differ, both outcomes pay. The
two parities differ on exactly half the orientations.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 1800000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {j : J}

theorem toggled_even {i k t : J} (b d e : Bool) (it : i ≠ t) (kt : k ≠ t)
    (s : J → Bool) :
    evenSigns i k t b d e (flip t s) ↔ ¬evenSigns i k t b d e s := by
  have opp : pop (decide (s t = e)) + pop (decide ((!s t) = e)) = 1 := by
    cases e <;> cases hx : s t <;> simp [pop]
  simp only [evenSigns,Nat.even_iff,flip,it,kt,↓reduceIte]
  omega

theorem triple_signs (a b p q : Prop) :
    ind (a ∨ b) + ind (a ∧ b) * ind (¬(p ↔ q)) ≤
      ind ((a ∧ p) ∨ (b ∧ q)) + ind ((a ∧ ¬p) ∨ (b ∧ ¬q)) := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hp : p <;> by_cases hq : q <;>
    norm_num [ind,ha,hb,hp,hq]

namespace ResidualPair
variable (q : D.SinglePair j) (P : ResidualPair D (row q))
def aSign := evenSigns q.i P.k P.t q.b P.d P.e
def bSign := evenSigns q.i P.k P.z q.b (!P.d) P.f
def mismatch (s : J → Bool) := ¬(P.aSign q s ↔ P.bSign q s)
def bothflip (s : J → Bool) := flip P.t (flip P.z s)

theorem retained (hh : D.Distinct) (top : D.Top (D.ht q.i) (D.mark q.k))
    (s : J → Bool) :
    (P.aSign q (flip P.z s) ↔ P.aSign q s) ∧ (P.bSign q (flip P.t s) ↔ P.bSign q s) := by
  have l := D.lower_top P.top (D.translate _ top q.b)
  simp only [aSign,bSign,evenSigns,flip,P.distinct hh,(P.distinct hh).symm,D.ht_ne P.tk,
    D.ht_ne P.zk,D.ht_ne (P.tk.trans l),D.ht_ne (P.zk.trans l),↓reduceIte,iff_self,and_self]

theorem reversed (hh : D.Distinct) (top : D.Top (D.ht q.i) (D.mark q.k))
    (s : J → Bool) :
    (P.aSign q (P.bothflip q s) ↔ ¬P.aSign q s) ∧
    (P.bSign q (P.bothflip q s) ↔ ¬P.bSign q s) := by
  have l := D.lower_top P.top (D.translate _ top q.b)
  constructor
  · exact (toggled_even _ _ _ (D.ht_ne (P.tk.trans l)) (D.ht_ne P.tk) _).trans
      (not_congr (P.retained q hh top s).1)
  exact (P.retained q hh top (flip P.z s)).2.trans
    (toggled_even _ _ _ (D.ht_ne (P.zk.trans l)) (D.ht_ne P.zk) s)

variable [Fintype J]

theorem mismatch_mean (hh : D.Distinct) (top : D.Top (D.ht q.i) (D.mark q.k))
    (b C : Bool) :
    D.stageMean j b C false (fun x s =>
      (Profile.single q).event 33 x s * (ind (P.mask .all x) * ind (P.mismatch q s))) =
    eventMass q P .all b C / 2 := by
  let X : Draw J A := fun x s =>
    (Profile.single q).event 33 x s * (ind (P.mask .all x) * ind (P.mismatch q s))
  have ki := D.lower_top P.top (D.translate _ top q.b)
  have ti := P.tk.trans ki
  have tj := D.ht_ne (ti.trans (q.earlier.trans q.below))
  have eq (x : Mask A) (s : J → Bool) :
      X x s + X x (flip P.t s) = (Profile.single q).event 33 x s * ind (P.mask .all x) := by
    have same : (Profile.single q).event 33 x (flip P.t s) = (Profile.single q).event 33 x s := by
      apply ind_iff
      exact ⟨fun h => by simpa only [flip_flip] using jb_flip q ti x _ h,jb_flip q ti x s⟩
    have a : P.aSign q (flip P.t s) ↔ ¬ P.aSign q s :=
      toggled_even _ _ _ (D.ht_ne ti) (D.ht_ne P.tk) s
    have ph : ind (P.mismatch q s) + ind (P.mismatch q (flip P.t s)) = 1 := by
      unfold mismatch
      rw [a,(P.retained q hh top s).2]
      by_cases u : P.aSign q s <;> by_cases v : P.bSign q s <;> simp [ind,u,v]
    unfold X
    rw [same,←mul_add,←mul_add,ph,mul_one]
  have step := congrArg (D.stageMean j b C false) (funext fun x => funext (eq x))
  rw [D.stage_add,stage_flip tj.symm b C false X] at step
  change D.stageMean j b C false X = _
  unfold eventMass
  linarith only [step]

theorem bothflip_mean (top : D.Top (D.ht q.i) (D.mark q.k)) (b C : Bool)
    (X : Draw J A) :
    D.stageMean j b C false (fun x s => X x (P.bothflip q s)) = D.stageMean j b C false X := by
  have l := (D.lower_top P.top (D.translate _ top q.b)).trans (q.earlier.trans q.below)
  unfold bothflip
  rw [stage_flip (D.ht_ne (P.zk.trans l)).symm b C false (fun x s => X x (flip P.t s)),
    stage_flip (D.ht_ne (P.tk.trans l)).symm b C false X]

theorem record_point (reg : D.Regular) (hh : D.Distinct)
    (Z : D.Family) (w : OwnerPlan Z) (hw : NeedsReadable w) (ht : TrianglesNeed w)
    (top : D.Top (D.ht q.i) (D.mark q.k)) (no : ¬D.Represented (D.mark q.k))
    (x : Mask A) (s : J → Bool) (e : ((Profile.single q).item x s).key = 33) :
    let X := panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b)
    ind (P.mask .any x) + ind (P.mask .all x) * ind (P.mismatch q s) ≤
      X x s + X x (P.bothflip q s) := by
  intro X
  let a := x (D.mark P.k) = 0 ∧ x (D.mark P.t) = 0
  let b := x (D.mark P.k) = 0 ∧ x (D.mark P.z) = 0
  have ai : P.mask .any x ↔ a ∨ b := by simp only [mask,a,b];tauto
  have ab : P.mask .all x ↔ a ∧ b := by simp only [mask,a,b];tauto
  have ki := D.lower_top P.top (D.translate _ top q.b)
  have hz : number (Z q.k).code = 0 := no_code no
  have pay (v : J → Bool) (ev : ((Profile.single q).item x v).key = 33) :
      ind ((a ∧ P.aSign q v) ∨ (b ∧ P.bSign q v)) ≤ X x v := by
    unfold ind
    split
    next h =>
      rcases h with ⟨⟨km,tm⟩,sg⟩|⟨⟨km,zm⟩,sg⟩
      · exact triple_B_payment reg hh Z w hw ht q hz P.tk ki P.left x v km tm ev sg
      exact triple_B_payment reg hh Z w hw ht q hz P.zk ki P.right x v km zm ev sg
    exact jb_nonnegative Z w q x v
  have ev := jb_flip q (P.tk.trans ki) x _ (jb_flip q (P.zk.trans ki) x s e)
  have hi := pay (P.bothflip q s) ev
  rw [(P.reversed q hh top s).1,(P.reversed q hh top s).2] at hi
  rw [ind_iff ai,ind_iff ab]
  exact (triple_signs _ _ _ _).trans (add_le_add (pay _ e) hi)

end ResidualPair
end Reservations.Selection.System.Transfer
