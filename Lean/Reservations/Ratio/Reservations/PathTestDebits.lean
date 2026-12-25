import Reservations.PathHeavyDirections

/-!
# Section 6.3, blocked and unblocked charges

G contains the unreserved ancestor and regional attachments. Its parity
determines whether the tests at U contribute to d_* and Q_test or to B_o.
At positive unblocked tests the high-end increment remains available for
the bypass deduction D^+.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.HeavyDirections
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Residual
set_option maxHeartbeats 2100000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  {q : Schedule R R.children} {H T : Labels q.final.card} {J : Finset (Piece n)}
  (A : q.HeavyDirections J H T) (G : Edges n) (D : Finset (Piece n)) {U : Piece n}

def unblockedMass (U : Piece n) :=
  if Even (crossings U G) then testMass x U (A.tests U) else 0

def incidence (U : Piece n) :=
  if Even (crossings U G) then q.testShare U (A.tests U) else 0

def weight (U : Piece n) :=
  if Even (crossings U G) then q.testWeight U (A.tests U) else 0

def blockedCount (U : Piece n) :=
  if Even (crossings U G) then 0 else A.testSlot U

def bypassShare (U : Piece n) :=
  if Even (crossings U G) ∧ U ∈ D then
    ∑ V ∈ (A.tests U).filter (fun V => 0 < q.testCredit U V), surcharge x V
  else 0

def testCharge (U : Piece n) :=
  A.weight G U + (Column.f:ℝ)*A.blockedCount G U

theorem weight_eq (hx : x ∈ subtourLP n) (hj : J ∈ q.cyclic) (hu : U ∈ J ∩ q.ordinary) :
    A.weight G U = A.unblockedMass G U - A.incidence G U := by
  rw [weight,unblockedMass,incidence]
  split
  · exact q.selected_weight hx hj hu (A.tests_sub U)
  exact (sub_self _).symm

theorem weight_nn (U) : 0 ≤ A.weight G U :=
  ite_nonneg (sum_nonneg fun _ _ => le_max_left _ _) le_rfl

theorem bypass_nn (U) : 0 ≤ A.bypassShare G D U :=
  ite_nonneg (sum_nonneg fun _ _ => surcharge_nn _) le_rfl

theorem bypass_le (U) : A.bypassShare G D U ≤ ∑ V ∈ A.tests U, surcharge x V := by
  rw [bypassShare]
  split
  · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => surcharge_nn _)
  exact sum_nonneg fun _ _ => surcharge_nn _

theorem test_share (U : Piece n) :
    q.testShare U (A.tests U) ≤ A.testSlot U * q.loss U := by
  rw [testSlot,testShare]
  split
  · rw [one_mul]
    exact min_le_right _ _
  next he =>
    rw [testMass,not_nonempty_iff_eq_empty.mp he,sum_empty,zero_mul]
    exact min_le_left _ _

theorem test_debit (hx : x ∈ subtourLP n) (hq : q.Full)
    (hj : J ∈ q.cyclic) (hu : U ∈ J ∩ q.ordinary) :
    testMass x U (A.tests U) ≤ A.testCharge G U + A.testSlot U*q.loss U +
      (∑ V ∈ A.tests U, surcharge x V) - A.bypassShare G D U := by
  have h := q.selected_weight hx hj hu (A.tests_sub U)
  have hs := A.test_share U
  rw [testCharge,weight,blockedCount]
  by_cases he : Even (crossings U G)
  · rw [ite_eq_left he,ite_eq_left he]
    linarith only [h,hs,A.bypass_le G D U]
  rw [ite_eq_right he,ite_eq_right he,bypassShare,ite_eq_right (fun hh => he hh.1)]
  rcases (A.tests U).eq_empty_or_nonempty with ht|ht
  · simp [testMass,testSlot,ht]
  rw [show A.testSlot U = 1 from ite_eq_left ht] at hs ⊢
  linarith only [h,hs,q.blocked_one hx hq hj hu (A.tests_sub U)]

theorem blocked_sum :
    (∑ U ∈ J ∩ q.ordinary, A.blockedCount G U) =
      (((J ∩ q.ordinary).filter fun U => ¬ Even (crossings U G) ∧ (A.tests U).Nonempty).card:ℝ) := by
  rw [← mul_one (((J ∩ q.ordinary).filter fun U =>
    ¬ Even (crossings U G) ∧ (A.tests U).Nonempty).card:ℝ),← nsmul_eq_mul,← sum_const,sum_filter]
  refine sum_congr rfl fun U _ => ?_
  rw [blockedCount,testSlot]
  split_ifs <;> tauto

end Reservations.Bands.Region.Schedule.HeavyDirections
