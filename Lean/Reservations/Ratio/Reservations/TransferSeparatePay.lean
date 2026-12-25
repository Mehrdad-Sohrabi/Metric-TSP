import Reservations.TransferSeparateRows

/-!
# Average payment supplied by the higher donor

At w=0, one orientation supplies a full payment directly. When the
lower slot is positive or inactive the other orientation supplies
a full payment through the pair unless the lower panel is covered.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.Separate
open Finset Parity LocalBits Signed Signed.Table Classical Joint
set_option maxHeartbeats 1750000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {j i k M : J} {q : D.SinglePair j} {a : A}

variable [Fintype J] {Z : D.Family} {P : OwnerPlan Z}

structure Good (g : Frame q) (P : OwnerPlan Z) : Prop where
  readable : NeedsReadable P
  excluded : TopExclusion D
  pair : PairFunding P
  high : Z g.H = .single g.p

def original (q : D.SinglePair j) (P : OwnerPlan Z) :=
  clipSum (P.src j q.k q.c) (P.src j q.i q.b)

namespace Frame
variable (g : Frame q) (U : Window q)
    {x : Mask A} {s : J → Bool}

def win (x : Mask A) (s : J → Bool) := x g.T ≠ 0 ∨ s g.p.i = g.p.b

theorem key_active (ex : TopExclusion D) (reg : D.Regular) (hh : D.Distinct) :
    ¬ D.pairedChild g.H :=
  ex _ g.p _ _ _ g.pair (g.low.le.trans_eq (g.mark_top reg hh).symm)

theorem sides_active (on : ((Profile.single q).item x s).key = U.key) :
    x (D.mark g.H) = 0 ∧ s g.H ≠ g.h ∧ x (D.mark g.L) = 0 ∧ s g.L ≠ g.l := by
  obtain ⟨ak,nk,ai,ni⟩ := active_two q U.keys on
  rcases g.sides with ⟨a,b,c,d⟩|⟨a,b,c,d⟩ <;> rw [a,b,c,d] <;> exact ⟨by assumption,by assumption,by assumption,by assumption⟩

theorem sides_clip (P : OwnerPlan Z) (x : Mask A) (s : J → Bool) :
    original q P x s = min 1 (P.src j g.H g.h x s + P.src j g.L g.l x s) := by
  rcases g.sides with ⟨a,b,c,d⟩|⟨a,b,c,d⟩
  · rw [a,b,c,d];rfl
  rw [a,b,c,d,add_comm];rfl

theorem keep (hh : D.Distinct) (s : J → Bool) (t : Bool) :
    let u := writeBit g.p.k g.p.c t s
    u g.H = s g.H ∧ u g.L = s g.L ∧ (g.win x u ↔ g.win x s) := by
  have h : g.H ≠ g.p.k := fun e => g.p.below.ne (congrArg D.ht e.symm)
  have l : g.p.i ≠ g.p.k := fun e => g.p.earlier.ne (congrArg D.ht e)
  simp only [readOther h,readOther (g.diff hh).symm,win,readOther l,and_self]

theorem upperToken (ah : x (D.mark g.H) = 0) (al : x (D.mark g.L) = 0)
    (bit : x g.w = 0) :
    (g.win x s → s g.p.k = g.p.c → token (Joint.key g.p x s) = 2) ∧
    (g.win x s → s g.p.k = !g.p.c → token (Joint.key g.p x s) = 0) ∧
    (¬g.win x s → s g.p.k = !g.p.c → token (Joint.key g.p x s) = 2) := by
  have v : x (D.value g.p.k g.p.c) = 0 := by
    rw [g.p.pair,map_add] at ah
    unfold w at bit
    rwa [bit,zero_add] at ah
  have m : x (D.mark g.p.k) = 0 := by
    rw [g.sum,map_add,bit,zero_add] at al
    exact al
  change x (D.value g.p.i g.p.b) = 0 at bit
  unfold win T Joint.key symbol
  rw [bit,v,m]
  have test : ∀ (a : F) (l u : Bool),
      let k := 10 * digit 0 a l + digit 0 0 u
      ((a ≠ 0 ∨ l = true) → u = true → token k = 2) ∧
      ((a ≠ 0 ∨ l = true) → u = false → token k = 0) ∧
      (¬(a ≠ 0 ∨ l = true) → u = false → token k = 2) := by decide +kernel
  have h := test (x (D.mark g.p.i)) (decide (s g.p.i = g.p.b)) (decide (s g.p.k = g.p.c))
  simp only [decide_eq_true_eq,decide_eq_false_iff_not] at h
  have eq : ¬s g.p.k = g.p.c ↔ s g.p.k = !g.p.c := by cases s g.p.k <;> cases g.p.c <;> decide
  rwa [eq] at h

theorem positive (gd : Good g P) (on : ((Profile.single q).item x s).key = U.key)
    (bit : x g.w = 0) (t : Bool) (h : (g.win x s ∧ t = true) ∨ (¬g.win x s ∧ t = false) ∨
      (g.win x s ∧ t = false ∧ ¬(Z g.L).protectedAt x (writeBit g.p.k g.p.c t s))) :
    1 ≤ original q P x (writeBit g.p.k g.p.c t s) := by
  let u := writeBit g.p.k g.p.c t s
  obtain ⟨a,n,c,r⟩ := g.sides_active U on
  obtain ⟨eu,ev,ew⟩ := g.keep (x:=x) U.hh s t
  have nh : u g.H ≠ g.h := fun e => n (eu.symm.trans e)
  have nl : u g.L ≠ g.l := fun e => r (ev.symm.trans e)
  have test := g.upperToken (s:=u) a c bit
  have paid := token_paid gd.readable g.p gd.high (g.key_active gd.excluded U.reg U.hh)
    g.belowH a nh
  rw [g.sides_clip]
  apply le_min le_rfl
  have pt : t = true → u g.p.k = g.p.c := by simp [u,writeBit]
  have nt : t = false → u g.p.k = !g.p.c := by simp [u,writeBit]
  have full (e : token (Joint.key g.p x u) = 2) : 1 ≤ P.src j g.H g.h x u + P.src j g.L g.l x u := by
    have h := paid.1
    rw [e,Nat.cast_ofNat] at h
    linarith only [h,(P.src_range j g.L g.l x u).1]
  rcases h with ⟨yes,t⟩|⟨no,t⟩|⟨yes,t,hp⟩
  · exact full (test.1 (ew.mpr yes) (pt t))
  · exact full (test.2.2 (mt ew.mp no) (nt t))
  have e := test.2.1 (ew.mpr yes) (nt t)
  have mk : x (D.mark g.p.k) = 0 := by rw [← g.identity,map_add,c,bit,zero_add]
  have val : x g.v = 0 := by rw [v,← cancel_left g.pair,map_add,a,c,zero_add]
  have ev : D.PairEventAt x u g.H g.L g.p.k (!g.p.c) := ⟨a,c,g.pair,mk,val,nt t⟩
  exact (gd.pair _ _ _ _ _ _ ev (paid.2 e) hp).trans (add_le_add
    (request_src U.reg U.hh gd.readable g.belowH a nh)
    (request_src U.reg U.hh gd.readable g.belowL c nl))

end Frame

end Reservations.Selection.System.Transfer.Separate

#print axioms Reservations.Selection.System.Transfer.Separate.Frame.positive
