import Reservations.PaperAdjustedMask

/-!
# Orientation bound for the actual lower donor

The two-slot profile uses the four possible lower signs and the
double profile uses eight. Every corresponding flip preserves the
stage law at the parent.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 2400000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {i j : J}

def smallDraw (p : D.Profile i) : Draw J A :=
  fun x s => smallPay p.code (p.read x s)

def fourSigns (a b : J) (f : Draw J A) : Draw J A :=
  fun x s => f x s + f x (flip a s) + f x (flip b s) + f x (flip a (flip b s))

def eightSigns (P : D.Doubled i) (f : Draw J A) : Draw J A :=
  fun x s => fourSigns P.k P.l f x s + fourSigns P.k P.l f x (flip P.i s)

theorem eight_stage (P : D.Doubled i) (hj : D.ht i < D.ht j)
    (b C d : Bool) (f : Draw J A) :
    D.stageMean j b C d (eightSigns P f) = 8 * D.stageMean j b C d f := by
  have ij := (D.ht_ne (P.top.trans hj)).symm
  have kj := (D.ht_ne (P.lt.trans (P.top.trans hj))).symm
  have lj := (D.ht_ne (P.lt'.trans (P.top.trans hj))).symm
  unfold eightSigns
  rw [D.stage_add,stage_flip ij]
  unfold fourSigns
  rw [D.stage_add,D.stage_add,D.stage_add,stage_flip lj b C d (fun x s => f x (flip P.k s)),
    stage_flip kj b C d f, stage_flip lj b C d f]
  ring

theorem small_single (p : D.SinglePair i) (x : Mask A) (s : J → Bool)
    (on : x (D.mark i) = 0)
    (test : number (Profile.single p).code = 100 ∨ x (D.value i p.zero) = 1) :
    orbit_sum p (smallDraw (Profile.single p)) x s ≤ 2 := by
  have ok : (Profile.single p).code = .l100 ∨
      (Profile.single p).code = .l200 ∧ x (D.value i p.zero) = 1 := by
    by_cases pair : D.pairedChild i
    · right
      exact ⟨by simp [Profile.code,pair],test.resolve_left
        (by rw [code_single_paired p pair];decide)⟩
    left
    simp [Profile.code,pair]
  have vals : x (D.value p.k p.c) = x (D.value p.i p.b) := by
    apply add_left_cancel (a:=x (D.value p.i p.b))
    rw [←map_add,←p.pair,on,double_zero]
  have ne := D.ht_ne p.earlier
  have ni := D.ht_ne (p.earlier.trans p.below)
  have nk := D.ht_ne p.below
  simp only [orbit_sum,smallDraw,Profile.read,singlePanel,symbol,on,vals,flip,ne,ne.symm,
    ni,nk,↓reduceIte,label_flip]
  exact small_two _ _ ok _ _ _ _ _ _

theorem small_double (P : D.Doubled i) (x : Mask A) (s : J → Bool)
    (on : x (D.mark i) = 0) (test : x (D.value i P.zero) = 1) :
    eightSigns P (smallDraw (Profile.double P)) x s ≤ 4 := by
  have left : x (D.value P.i P.d) = x (D.value P.k P.b) := by
    apply add_right_cancel (b:=x (D.value P.k P.b))
    rw [←map_add,←P.left,on,double_zero]
  have right : x (D.value P.i (!P.d)) = x (D.value P.l P.c) := by
    apply add_right_cancel (b:=x (D.value P.l P.c))
    rw [←map_add,←P.right,on,double_zero]
  have mark : x (D.mark P.i) = x (D.value P.k P.b) + x (D.value P.l P.c) := by
    rw [P.parent,map_add]
  have coin (y : Bool) : decide (y = !P.d) = !decide (y = P.d) := by
    cases y <;> cases e : P.d <;> decide
  have ne := D.ht_ne P.lt
  have ne' := D.ht_ne P.lt'
  have ni := D.ht_ne P.top
  have nk := D.ht_ne (P.lt.trans P.top)
  have nl := D.ht_ne (P.lt'.trans P.top)
  simp only [eightSigns,fourSigns,smallDraw,Profile.read,doublePanel,symbol,on,left,right,mark,test,
    flip,ne,ne.symm,ne',ne'.symm,ni,nk,nl,P.ne,P.ne.symm,↓reduceIte,coin,label_flip]
  exact small_three _ (code_double P) _ _ _ _ _ _ _ _

end Reservations.Selection.System.Transfer
