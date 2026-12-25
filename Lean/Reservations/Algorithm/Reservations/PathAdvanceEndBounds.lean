import Reservations.PathAdvanceEndLedger

/-!
# Simultaneous numerical constraints after paying ends

The same end credit enters both estimates. Combining them with
weights 0.0304 and 0.9696 cancels the height term.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J I : Finset (Piece n)} {U V W X Y Z L P K D : Piece n}
  {H T : Labels q.final.card} {e : Label q.final.card}

def absentClaim (t m p k : ℕ) : ℕ :=
  if p = 2 ∧ k = 2 ∧ t = 6 ∧ m = t then 1 else 0

def endExcess (z h : ℕ) : ℤ := if z = 0 then 0 else 10*(h:ℤ)

def endBounds (t p k m h i u z d : ℕ) (a : ℤ) : Prop :=
  742*a + 484*((k:ℤ)-1) + 200*i <
    49*(p:ℤ) + 354*h + 418*z + 117*d + endExcess z h ∧
  388*a + 337*((k:ℤ)-1) + 6*i + 200*(absentClaim t m p k:ℤ) <
    53*(p:ℤ) + specialFee t m p + 199*u + 418*z + 117*d + endExcess z h

theorem BranchBatch.absent_count {B : q.BlockTrees} (N : q.BranchBatch (B.heavy J) T J) :
    N.claimants.card + absentClaim (q.terminals J).card (q.marked J).card (q.isolates J).card
      (q.heavyClasses (B.heavy J) J).card ≤ (q.isolates J).card := by
  unfold absentClaim
  split
  next yes =>
    have h := N.special_claims yes.1 yes.2.1 yes.2.2.1 yes.2.2.2
    omega
  exact N.claim_count

theorem end_remainder_int (q : Schedule R R.children) (J : Finset (Piece n)) :
    1000*q.endRemainder J ≤ (endExcess (q.cycles J) (q.marked J \ q.isolates J).card:ℝ) := by
  unfold endExcess
  split
  next zero => rw [endRemainder,ite_eq_left zero]; norm_num
  push_cast
  linarith only [q.end_remainder_cap J,Nat.cast_nonneg (α:=ℝ) (q.marked J \ q.isolates J).card]

namespace PriceRun
open Step Residual Route Paths.Search
variable {B : q.BlockTrees} {S : q.PriceSeed} (P : PriceRun S B)
  (A : RegionalDirections B P.tree) (G : Edges n)

def endTest (J : Finset (Piece n)) :=
  endBounds (q.terminals J).card (q.isolates J).card (q.heavyClasses (B.heavy J) J).card
    (q.marked J).card (q.marked J \ q.isolates J).card (q.isolates J ∩ q.marked J).card
    (q.isolates J \ q.marked J).card (q.cycles J) (P.discounted J).card (q.spare (B.heavy J) J)

theorem end_test (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (hj : q.relevant J) (hp : 2 ≤ (q.isolates J).card)
    (pos : 0 < P.localGap A G J) : P.endTest J := by
  have hb := (mem_filter.mp hj.1).1
  have b : q.BranchForest (B.heavy J) (q.portion P.tree J) J :=
    ⟨hj,P.order.priority hx hq _ hb,q.portion_forest A.tree hb,B.fixed_on A.extendsFixed hb⟩
  obtain ⟨N⟩ := b.has_batch
  have hk := q.classes_positive hj.2.1 (B.heavy J)
  have ht := q.classes_bound hj.1 b.base (q.relevant_two hj)
  have k : (1:ℝ) ≤ ((q.heavyClasses (B.heavy J) J).card:ℝ) := by exact_mod_cast hk
  have a : 0 ≤ (q.spare (B.heavy J) J:ℝ) :=
    by exact_mod_cast q.spare_nn hj.1 b.base (q.relevant_two hj)
  have ledger := P.discount_ledger A G N hx hq hs hsat
  have ends := end_payment_net hx hq hj
  have used := mul_nonneg tariff_values.2.1 (N.free_nn hx)
  have fee : (Column.ell:ℝ)*jointFee (q.terminals J).card (q.marked J).card
      (q.isolates J).card (q.heavyClasses (B.heavy J) J).card ≤
      0.365*(q.spare (B.heavy J) J:ℝ) +
      0.151*(((q.heavyClasses (B.heavy J) J).card:ℝ)-1) +
      0.001*(specialFee (q.terminals J).card (q.marked J).card (q.isolates J).card:ℝ) := by
    unfold spare
    push_cast
    linarith only [fee_special hk hp
      (show (q.isolates J).card + 2*(q.heavyClasses (B.heavy J) J).card ≤ (q.terminals J).card
        by omega) (card_le_card (q.mark_terminal_base J))]
  have save := mul_le_mul_of_nonneg_right missed_rates.2.1
    (Nat.cast_nonneg (α:=ℝ) (q.isolates J).card)
  have card := (Nat.cast_le (α:=ℝ)).mpr N.claim_count
  have absent := (Nat.cast_le (α:=ℝ)).mpr N.absent_count
  rw [Nat.cast_add] at absent
  have missing := Nat.cast_nonneg (α:=ℝ) (absentClaim (q.terminals J).card
    (q.marked J).card (q.isolates J).card (q.heavyClasses (B.heavy J) J).card)
  have first := N.end_rates hx hq
  have second := N.ticket_rates hx hq
  have third := N.end_tickets hx hq
  have out := q.end_remainder_int J
  unfold endTest endBounds
  constructor
  · apply (Int.cast_lt (R:=ℝ)).mp
    push_cast
    linarith only [ledger,first,ends,used,save,card,pos,out,end_height_cap hx hq hj,
      Nat.cast_nonneg (α:=ℝ) (q.marked J \ q.isolates J).card]
  apply (Int.cast_lt (R:=ℝ)).mp
  push_cast
  linarith only [ledger,first,second,third,ends,used,save,fee,pos,out,absent,missing,a,k,
    Nat.cast_nonneg (α:=ℝ) (q.isolates J).card,
    Nat.cast_nonneg (α:=ℝ) (q.isolates J ∩ q.marked J).card,
    Nat.cast_nonneg (α:=ℝ) (q.isolates J \ q.marked J).card,
    Nat.cast_nonneg (α:=ℝ) (specialFee (q.terminals J).card (q.marked J).card (q.isolates J).card)]

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.end_test
