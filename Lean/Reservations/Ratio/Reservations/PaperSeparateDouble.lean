import Reservations.TransferSeparateUnits
import Reservations.TransferSeparateOffer

/-!
# Reading the actual double panel for the lower endpoint

The three signs used by the double panel lie strictly below the
upper witness pivot. Neither its token nor its coverage test changes
when we supply the two possible signs at that pivot.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.Separate.Frame
open Finset Parity LocalBits Signed Signed.Table Classical Joint
set_option maxHeartbeats 2100000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j i : J} {q : D.SinglePair j} {Z : D.Family} {P : OwnerPlan Z}
    (g : Frame q) (U : Window q) (r : D.Doubled g.L)

def observedD (x : Mask A) (s : J → Bool) :=
  dKey (x (D.value r.k r.b)) (x (D.value r.l r.c)) (x (D.mark r.k)) (x (D.mark r.l))
    (decide (s r.i = r.d)) (decide (s r.k = r.b)) (decide (s r.l = r.c))

theorem actualD (x : Mask A) (s : J → Bool) : IsDKey (g.observedD r x s) :=
  ⟨_,_,_,_,_,_,_,rfl⟩

theorem levelD (reg : D.Regular) (hh : D.Distinct) :
    D.ht r.i = level D g.L :=
  D.unique_top (D.repr_top _ _ r.lt r.left) (D.height_top reg (hh.nz _))

theorem readD (reg : D.Regular) (hh : D.Distinct)
    {x : Mask A} {s : J → Bool} (on : x (D.mark g.L) = 0) (neg : s g.L ≠ g.l)
    (t : Bool) :
    (Profile.double r).read x (writeBit g.p.k g.p.c t s) =
      ⟨x (D.value g.L g.l),0,decide ((!g.l) = r.zero),g.observedD r x s⟩ := by
  have t₀ := (g.levelD r reg hh).trans_lt g.low
  have t₁ := r.lt.trans t₀
  have t₂ := r.lt'.trans t₀
  have left : x (D.value r.i r.d) = x (D.value r.k r.b) := by
    apply add_right_cancel (b:=x (D.value r.k r.b))
    rw [←map_add,←r.left,on,double_zero]
  have right : x (D.value r.i (!r.d)) = x (D.value r.l r.c) := by
    apply add_right_cancel (b:=x (D.value r.l r.c))
    rw [←map_add,←r.right,on,double_zero]
  have mark : x (D.mark r.i) = x (D.value r.k r.b) + x (D.value r.l r.c) := by
    rw [r.parent,map_add]
  have coin : decide (s r.i = !r.d) = !decide (s r.i = r.d) := by
    cases s r.i <;> cases r.d <;> decide
  simp only [Profile.read,doublePanel,observedD,dKey,symbol,left,right,mark,on,active_bit r.zero g.l on,
    readOther (g.diff hh).symm,readOther (D.ht_ne t₀).symm,readOther (D.ht_ne t₁).symm,
    readOther (D.ht_ne t₂).symm,coin,bool_neP neg]

theorem lower_double (gd : Good g P) (r : D.Doubled g.L) (hz : Z g.L = .double r)
    (R : ℕ → ℕ) (le : ∀ k, IsDKey k → (R k : ℝ) / 1024 ≤ tableSource (Profile.double r).code
      ⟨if U.z then 0 else 1,0,decide ((!g.l) = r.zero),k⟩) :
    7/16 + U.mu (fun x s =>
      let k := dKey (x (D.value r.k r.b)) (x (D.value r.l r.c)) (x (D.mark r.k)) (x (D.mark r.l))
        (decide (s r.i = r.d)) (decide (s r.k = r.b)) (decide (s r.l = r.c))
      rebate (x g.w) (decide (g.win x s)) ((R k : ℝ)/1024) (doubleCovered k)) ≤
      U.mu (original q P) := by
  let Y : Draw J A := fun x s => (R (g.observedD r x s) : ℝ) / 1024
  let B := fun x s => doubleCovered (g.observedD r x s)
  refine g.offer U gd Y B ?_ ?_
  · intro x s t on
    obtain ⟨_,_,al,nl⟩ := g.sides_active U on
    have bound := table_src gd.readable g.belowL al
      (k:=g.L) (b:=g.l) (s:=writeBit g.p.k g.p.c t s)
      (by rw [readOther (g.diff U.hh).symm];exact nl)
    have val : x (D.value g.L g.l) = if U.z then 0 else 1 := by
      by_cases z : U.z
      · have key : ((Profile.single q).item x s).key = 55 := by simpa [Window.key,z] using on
        obtain ⟨l,h⟩ := (key55_iff q x s).mp key
        rw [ite_eq_left z]
        rcases g.sides with ⟨_,f,_,b⟩|⟨_,f,_,b⟩
        · rw [f,b];exact (symbol_five.mp l).2.1
        rw [f,b];exact (symbol_five.mp h).2.1
      have key : ((Profile.single q).item x s).key = 33 := by simpa [Window.key,z] using on
      obtain ⟨l,h⟩ := (key33_iff q x s).mp key
      rw [ite_eq_right z]
      rcases g.sides with ⟨_,f,_,b⟩|⟨_,f,_,b⟩
      · rw [f,b];exact (symbol_three.mp l).2.1
      rw [f,b];exact (symbol_three.mp h).2.1
    rw [hz,g.readD r U.reg U.hh al nl t,val] at bound
    exact (le _ (g.actualD r x s)).trans bound
  intro x s on off
  obtain ⟨_,_,al,nl⟩ := g.sides_active U on
  intro protected₀
  rw [hz,Profile.protectedAt] at protected₀
  rcases protected₀ with h|⟨_,h⟩
  · have := code_double r
    omega
  have hit : ((Profile.double r).item x (writeBit g.p.k g.p.c false s)).key =
      g.observedD r x s := by
    rw [Profile.item,((Profile.double r).transition x (writeBit g.p.k g.p.c false s)).1,g.readD r U.reg U.hh al nl false]
  rw [hit] at h
  exact Bool.false_ne_true (off.symm.trans h)

end Reservations.Selection.System.Transfer.Separate.Frame
#print axioms Reservations.Selection.System.Transfer.Separate.Frame.lower_double
