import Reservations.IsoTodayCensus
/-!
# §13, halving the cost of the sole residual triple

For the pair using the opposite lower slot, the upper and lower
donor marks are both active. Outside coverage their signs must
disagree. The third sign is then forced positive. Flipping the upper
and the third signs preserves triple parity, so the uncovered event
uses at most half the triple count.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.Isolated
open Finset Parity LocalBits UpperPanel
set_option maxHeartbeats 3200000
set_option maxRecDepth 14000
set_option linter.unusedSectionVars false

theorem even_flip : ∀ a b c u v w : Bool,
    Even (pop (decide ((!a)=u)) + pop (decide (b=v)) + pop (decide ((!c)=w))) ↔
      Even (pop (decide (a=u)) + pop (decide (b=v)) + pop (decide (c=w))) := by
  simp only [Nat.even_iff]
  decide +kernel

theorem even_last : ∀ a b c : Bool, a ≠ b →
    Even (pop (!a) + pop (!b) + pop c) → c = true := by
  simp only [Nat.even_iff]
  decide +kernel

open scoped Classical
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j M : J} {d : Bool} {q : D.SinglePair j}
    {x : Mask A} {s : J → Bool}

theorem active_side (act : x (D.mark j) = 0)
    (off : ¬(Profile.single q).protectedAt x s)
    (ev : activeTriple q q.i M (!q.b) d x s) : s M = d := by
  have xp : x (D.value q.k q.c) = x (D.value q.i q.b) := by
    rw [q.pair,map_add] at act
    exact add_left_cancel (act.trans (double_zero _).symm)
  have diff : decide (s q.k = q.c) ≠ decide (s q.i = q.b) := by
    intro same
    apply off
    apply owner_paid q x s xp rfl ev.1
    simp [ownCover,ev.2.1,same]
  have sg := ev.2.2.2
  unfold evenSigns at sg
  rw [flip_flag,flip_flag] at sg
  exact of_decide_eq_true (even_last _ _ _ diff sg)

theorem half_bound (reg : D.Regular) (hh : D.Distinct)
    (lt : D.ht M < D.ht q.i) (eq : row q = D.value q.i (!q.b) + D.value M d)
    {E : Mask A → (J → Bool) → Prop}
    (dom : ∀ x s, E x s → ¬(Profile.single q).protectedAt x s ∧
      activeTriple q q.i M (!q.b) d x s) : counted D j E ≤ 512 := by
  let B : RowPair D (row q) := ⟨q.i,M,!q.b,d,lt,eq⟩
  let turn := fun s : J → Bool => flip q.k (flip M s)
  have mk : M ≠ q.k := fun e => (lt.trans q.earlier).ne (congrArg D.ht e)
  have km := mk.symm
  have ik : q.i ≠ q.k := fun e => q.earlier.ne (congrArg D.ht e)
  have im : q.i ≠ M := fun e => lt.ne (congrArg D.ht e.symm)
  have back (x s) : activeTriple q q.i M (!q.b) d x (turn s) ↔
      activeTriple q q.i M (!q.b) d x s := by
    simp only [activeTriple,evenSigns,turn,flip,ite_eq_right km,ite_eq_right ik,ite_eq_right im,
      ite_eq_right mk,ite_true,even_flip]
  have bill (x s) (ev : activeTriple q q.i M (!q.b) d x s) : B.bill x s = 1 := by
    obtain ⟨a,b,c,g⟩ := ev
    simp [B,RowPair.bill,tripleCharge,miss,ind,a,b,c,g]
  let f : Draw J A := fun x s => miss (D.mark j) x * ind (E x s)
  have cmp : D.mean (fun x s => f x s + f x (turn s)) ≤
      D.mean (fun x s => miss (D.mark j) x * B.bill x s) := by
    apply D.mean_mono
    intro x s
    by_cases act : x (D.mark j) = 0
    swap
    · simp [miss,f,ind,act]
    by_cases e : E x s
    · obtain ⟨off,ev⟩ := dom x s e
      have side := active_side act off ev
      have no : ¬E x (turn s) := by
        intro h
        obtain ⟨off',ev'⟩ := dom x (turn s) h
        have opp : (turn s) M = d := active_side act off' ev'
        simp [turn,flip,mk,side] at opp
      simp [miss,f,ind,act,e,no,bill x s ev]
    by_cases h : E x (turn s)
    · have active := (back x s).mp (dom x (turn s) h).2
      simp [miss,f,ind,act,e,h,bill x s active]
    simpa [miss,f,ind,act,e,h] using B.bill_nn x s
  have feq : D.mean (fun x s => f x (turn s)) = D.mean f :=
    (D.mean_flip M (fun x s => f x (flip q.k s))).trans (D.mean_flip q.k f)
  rw [D.mean_add,feq] at cmp
  have cost : D.chargeMean j B.bill = 1/16 := B.cost reg hh
  unfold chargeMean at cost
  change 16384 * (2 * D.mean f) ≤ _
  linarith only [cmp,cost]

end Reservations.Selection.System.Transfer.Isolated
#print axioms Reservations.Selection.System.Transfer.Isolated.half_bound
