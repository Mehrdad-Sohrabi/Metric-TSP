import Reservations.TransferReady

/-!
# The state table and the residual split

A table specifies the four state pairs at each directed incidence.
A vertex already committed to full primary payment takes all of
a shared charge when the other vertex has no such payment.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Classical
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {i j k : J} {b : Bool}
    {x y : Mask A} {s t : J → Bool}

def own (D : System I J A) (j : J) (x : Mask A) := decide (x (D.value j false) = 0)

structure StateTable (Z : D.Family) where
  val : J → J → J → Bool → Bool → Bool → ℝ
  bounds : ∀ j k i b C B, 0 ≤ val j k i b C B ∧ val j k i b C B ≤ 1
  flip : ∀ j k i b C B, val j k i b C B + val k j i b B C = 1
  swing : ∀ j k i b C B B', number (Z j).code = 0 →
    |val j k i b C B - val j k i b C B'| ≤ 2/3

namespace StateTable
variable (T : StateTable Z)

def share (j k i : J) (b : Bool) : Draw J A := fun x s =>
  if settled Z j x s then (if settled Z k x s then 1/2 else 1)
  else if settled Z k x s then 0
  else T.val j k i b (own D j x) (own D k x)

def split : Split D where
  share := T.share
  bounds := by
    intro j k i b x s
    unfold share
    split_ifs <;> first | (solve | norm_num) | exact T.bounds _ _ _ _ _ _

theorem add (j k i : J) (b : Bool) (x : Mask A) (s : J → Bool) :
    T.share j k i b x s + T.share k j i b x s = 1 := by
  unfold share
  split_ifs <;> first | (solve | norm_num) | exact T.flip _ _ _ _ _ _

theorem tied_value (tie : level D k = level D j) (x : Mask A) (s : J → Bool) :
    T.split.amount j k i b x s = T.share j k i b x s := by
  simp only [Split.amount,tie,lt_self_iff_false,ite_false,split]
  split
  · rfl
  exact (sub_eq_of_eq_add (T.add _ _ _ _ x s).symm)

theorem prior (reg : D.Regular) (hh : D.Distinct) (tie : level D k = level D j)
    (p : Prior D j x y s t) :
    settled Z j x s = settled Z j y t ∧ settled Z k x s = settled Z k y t ∧
      own D j x = own D j y := by
  have lj : level D j < D.ht j + 1 := Nat.lt_succ_of_lt (top_le reg hh j)
  have slot := p (readable_value (D:=D) j false)
  exact ⟨p (settled_at reg hh Z lj),p (settled_at reg hh Z (tie.trans_lt lj)),
    by simp only [own,slot]⟩

theorem state_rule (reg : D.Regular) (hh : D.Distinct) :
    StateRule Z (T.split.draw reg hh) where
  fixed j k i b eq tie x y s t p same := by
    obtain ⟨left,right,bit⟩ := prior (Z:=Z) reg hh tie p
    have e : own D k x = own D k y := by simp only [own,same]
    simp only [Split.draw,T.tied_value tie,share,left,right,bit,e]
  swing j k i b eq tie h0 x y s t p := by
    obtain ⟨left,right,bit⟩ := prior (Z:=Z) reg hh tie p
    simp only [Split.draw,T.tied_value tie,share,left,right,bit]
    split_ifs <;> first | (solve | norm_num) | exact T.swing _ _ _ _ _ _ _ h0

def forced (D : System I J A) (k : J) := D.Double k ∨ D.pairedChild k

def fee (j k i : J) (b C B : Bool) :=
  if forced D k then (1:ℝ) else T.val j k i b C B

theorem fee_nonneg (j k i : J) (b C B : Bool) : 0 ≤ T.fee j k i b C B := by
  unfold fee
  split
  · norm_num
  exact (T.bounds _ _ _ _ _ _).1

theorem clear_forced (h1 : number (Z j).code = 100) :
    ¬forced D j := by
  obtain ⟨q,_,np⟩ := single_of_code (Z:=Z) h1
  exact fun h => h.elim q.single np

end StateTable
end Reservations.Selection.System.Transfer

namespace Reservations.Cover.CycleTree.Order
open Finset TSPGap Parity Selection.System Selection.System.Transfer
open scoped Classical
set_option maxHeartbeats 1450000
set_option linter.unusedSectionVars false
variable {V I J : Type} [Fintype J] {B : Basis V I J} {s : Option I → V → F}
    {idx : J → ℕ} (o : CycleTree.Order B s idx) [Fintype (Owners B s)]
    (law : o.ChildLaw) (reg : o.system.Regular) (hh : o.system.Distinct)
    {Z : o.system.Family} (T : StateTable Z)

theorem state_table :
    StateRule Z (o.route law reg hh Z T.split).S where
  fixed j k i b eq tie x y s t p same := by
    simp only [route,DrawShares.dropDouble_σ,dropTwoD_σ,
      (T.state_rule reg hh).fixed _ _ _ _ eq tie _ _ _ _ p same]
  swing j k i b eq tie h0 x y s t p := by
    simp only [route,DrawShares.dropDouble_σ,dropTwoD_σ]
    split_ifs <;> first | (solve | norm_num) | exact (T.state_rule reg hh).swing _ _ _ _ eq tie h0 _ _ _ _ p

theorem table_share {j k i : Owners B s} {b : Bool}
    (x : Selection.Mask (J → F)) (t : Owners B s → Bool)
    (tie : Transfer.level o.system k = Transfer.level o.system j)
    (nf : ¬ StateTable.forced o.system k) :
    (o.route law reg hh Z T.split).S.σ j k i b x t ≤ T.share j k i b x t := by
  have nd : ¬o.system.Double k := fun h => nf (.inl h)
  have nt : ¬o.TwoOwner k := fun h => nf (.inr h.1)
  have nn : 0 ≤ T.share j k i b x t := (T.split.bounds _ _ _ _ _ _).1
  simp only [route,DrawShares.dropDouble_σ,dropTwoD_σ,nd,nt,ite_false,
    Split.draw,T.tied_value tie]
  split_ifs <;> first | exact nn | exact le_rfl

end Reservations.Cover.CycleTree.Order
#print axioms Reservations.Cover.CycleTree.Order.table_share
