import Reservations.TransferJointBounds

/-!
# Four fair designations including shared owners

Overwriting an independent designation with both possible values and
taking the average preserves every mean. A shared owner uses the last
value written, so its opposite designation contributes no new randomness.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.Joint
open Finset Parity LocalBits Classical
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {i j : J}

def writeBit (j : J) (b u : Bool) (s : J → Bool) : J → Bool :=
  fun i => if i = j then if u then b else !b else s i

theorem readBit (j : J) (b u : Bool) (s : J → Bool) :
    decide (writeBit j b u s j = b) = u := by
  cases b <;> cases u <;> simp [writeBit]

theorem readOpposite (j : J) (b u : Bool) (s : J → Bool) :
    decide (writeBit j b u s j = !b) = !u := by
  cases b <;> cases u <;> simp [writeBit]

theorem readOther (ne : i ≠ j) (b u : Bool) (s : J → Bool) :
    writeBit j b u s i = s i := ite_eq_right ne

def avg (j : J) (b : Bool) (f : Draw J A) : Draw J A :=
  fun x s => 1/2 * (f x (writeBit j b true s) + f x (writeBit j b false s))

theorem mean_avg [Fintype J] (D : System I J A) (j : J) (b : Bool) (f : Draw J A) :
    D.mean (avg j b f) = D.mean f := by
  have e : avg j b f = fun x s => 1/2 * (f x s + f x (flip j s)) := by
    funext x s
    unfold avg
    have self : writeBit j (s j) true s = s := by
      funext k
      by_cases eq : k = j <;> simp [writeBit,eq]
    have opp : writeBit j (s j) false s = flip j s := by
      funext k
      by_cases eq : k = j <;> simp [writeBit,flip,eq]
    by_cases h : b = s j
    · rw [h,self,opp]
    have ht : writeBit j b true s = flip j s := by
      rw [← opp,bool_neP h]
      rfl
    have hf : writeBit j b false s = s := by
      rw [bool_neP h]
      funext k
      by_cases eq : k = j <;> simp [writeBit,eq]
    rw [ht,hf,add_comm]
  rw [e,D.mean_mul,D.mean_add,D.mean_flip]
  ring

namespace Frame
variable {q : D.SinglePair j} (g : Frame q)

def score (x : Mask A) (s : J → Bool) : ℕ :=
  step (x g.c) (x g.z) (x g.H) (x g.K) (x g.T) (decide (s g.p.k = g.p.c))
    (decide (s g.p.i = g.p.b)) (decide (s g.r.i = g.r.b)) (decide (s g.M = g.d))

theorem overrides (hh : D.Distinct) (x : Mask A) (s : J → Bool) (u l r a : Bool) :
    g.score x (writeBit g.p.k g.p.c u (writeBit g.p.i g.p.b l
      (writeBit g.r.i g.r.b r (writeBit g.M g.d a s)))) =
    each g.pattern (x g.c) (x g.z) (x g.H) (x g.K) (x g.T) u l r a := by
  have up : g.p.i ≠ g.p.k := fun e => g.p.earlier.ne (congrArg D.ht e)
  have vp : g.r.i ≠ g.p.k := fun e => g.rz.ne (congrArg D.ht e)
  have mp : g.M ≠ g.p.k := fun e => g.short.ne (congrArg D.ht e)
  simp only [score,readBit,readOther up,readOther vp,readOther mp,each]
  by_cases cz : g.p.i = g.r.i
  · have b : g.r.b = !g.p.b := by rw [g.cPartners hh cz,Bool.not_not]
    have mx : g.M ≠ g.p.i := by
      intro h
      have eq : g.d = !g.p.b := bool_neP (fun e => g.cv hh (by rw [c,v,h,e]))
      exact g.zv hh (by rw [z,v,h,cz,b,eq])
    have mz : g.M ≠ g.r.i := fun e => mx (e.trans cz.symm)
    simp only [show g.pattern = .cz from ite_eq_left cz, readOther mx,readOther mz,
      readBit,← cz,b,readOpposite]
    rfl
  rw [readOther (Ne.symm cz),readBit]
  by_cases bc : g.M = g.p.i
  · have d : g.d = !g.p.b := bool_neP (fun e => g.cv hh (by rw [c,v,bc,e]))
    simp only [show g.pattern = .bc from by simp [pattern,cz,bc],bc,d,readOpposite]
    rfl
  rw [readOther bc]
  by_cases bz : g.M = g.r.i
  · have d : g.d = !g.r.b := bool_neP (fun e => g.zv hh (by rw [z,v,bz,e]))
    simp only [show g.pattern = .bz from by simp [pattern,cz,Ne.symm cz,bz],bz,d,readOpposite]
    rfl
  rw [readOther bz,readBit,show g.pattern = .apart from by simp [pattern,cz,bc,bz]]
  rfl

def weighted : Draw J A := fun x s => miss (D.mark q.k) x * miss (D.mark q.i) x * (g.score x s : ℝ)

def total (x : Mask A) : ℝ :=
  raw g.pattern (x g.c) (x g.z) (x g.H) (x g.K) (x g.T)

theorem counted [Fintype J] (hh : D.Distinct) :
    D.mean g.weighted = 1/16 * slice q g.total := by
  have e : avg g.M g.d (avg g.r.i g.r.b (avg g.p.i g.p.b (avg g.p.k g.p.c g.weighted))) =
      fun x _ => 1/16 * (miss (D.mark q.k) x * miss (D.mark q.i) x * g.total x) := by
    funext x s
    simp only [avg,weighted,g.overrides hh,total,raw,both,Nat.cast_add]
    ring
  have z := congrArg D.mean e
  simp only [mean_avg,D.mean_mul,D.mean_ignore] at z
  exact z

end Frame
end Reservations.Selection.System.Transfer.Joint
#print axioms Reservations.Selection.System.Transfer.Joint.Frame.counted
