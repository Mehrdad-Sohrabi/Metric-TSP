import Reservations.PathTestDebits

/-!
# Section 6.4, reduced deficits on the untested edges

Each grouped edge uses f at its witness. Among the other assignments,
an initial failure or main contact uses f. At the remaining assignments,
take the positive part only after adding all differences at that witness.
The increment at a positive unblocked bypass end stays available for D^+.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.HeavyDirections
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Residual
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  {q : Schedule R R.children} {H T : Labels q.final.card} {J : Finset (Piece n)}
  (A : q.HeavyDirections J H T)
  (group main : Piece n → Finset (Piece n)) {U V : Piece n}

def grouped (U) := A.untested U ∩ group U
def rest (U) := A.untested U \ group U
def flat (U) := A.rest group U ∩ main U
def assigned (U) := A.rest group U \ main U

def reduced (x : Vec n) (U V : Piece n) := max 0 (face x U V - surcharge x V)

def difference (q : Schedule R R.children) (U V : Piece n) :=
  reduced x U V - q.loss U

def pending (U) := max 0 (∑ V ∈ A.assigned group main U, difference q U V)
def beyond (U) := (Column.f:ℝ)*(A.flat group main U).card + A.pending group main U

theorem reduced_le (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (hu : U ∈ J ∩ q.ordinary) (hv : V ∈ A.untested U) :
    difference q U V ≤ (Column.f:ℝ) := by
  have hh := q.raw_deficit hx hq hj hu (A.held_sub U (mem_sdiff.mp hv).1)
  rw [difference,reduced,sub_le_iff_le_add]
  exact max_le (add_nonneg Incidence.paperPolicy.nonneg
    (q.loss_nn hx (q.ordinary_final (mem_inter.mp hu).2))) (by linarith only [hh])

theorem reduced_multi (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (hu : U ∈ J ∩ q.ordinary) {Z : Finset (Piece n)} (hz : Z ⊆ A.untested U) :
    (∑ V ∈ Z, difference q U V) ≤ (Column.f:ℝ)*Z.card := by
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun _ hv => A.reduced_le hx hq hj hu (hz hv)

theorem beyond_nn (U) : 0 ≤ A.beyond group main U :=
  add_nonneg (mul_nonneg Incidence.paperPolicy.nonneg (Nat.cast_nonneg _)) (le_max_left _ _)

theorem difference_total (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (hu : U ∈ J ∩ q.ordinary) :
    (∑ V ∈ A.untested U, difference q U V) ≤
      (Column.f:ℝ)*(A.grouped group U).card + A.beyond group main U := by
  have h₁ : A.grouped group U ⊆ A.untested U := inter_subset_left
  have h₂ : A.flat group main U ⊆ A.untested U := inter_subset_left.trans sdiff_subset
  rw [beyond,pending,← sum_inter_add_sum_sdiff (A.untested U) (group U),
    ← sum_inter_add_sum_sdiff (A.untested U \ group U) (main U)]
  exact add_le_add (A.reduced_multi hx hq hj hu h₁) (add_le_add
    (A.reduced_multi hx hq hj hu h₂) (le_max_right _ _))

theorem untested_debit (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (hu : U ∈ J ∩ q.ordinary) :
    testMass x U (A.untested U) ≤
      (A.untested U).card*q.loss U + (∑ V ∈ A.untested U, surcharge x V) +
      ((Column.f:ℝ)*(A.grouped group U).card + A.beyond group main U) := by
  refine le_trans ?_ (add_le_add le_rfl (A.difference_total group main hx hq hj hu))
  rw [← nsmul_eq_mul,← sum_const,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun V _ => ?_
  rw [difference,reduced]
  linarith only [le_max_right 0 (face x U V - surcharge x V)]

variable (G : Edges n) (D : Finset (Piece n))

theorem incidence_bound (hx : x ∈ subtourLP n) (hj : J ∈ q.cyclic)
    (hu : U ∈ J ∩ q.ordinary) :
    A.testSlot U*q.loss U + (A.untested U).card*q.loss U ≤
      q.loss U + (if q.complex J then q.loss U else 0) := by
  have h := mul_le_mul_of_nonneg_right (A.slots hj hu)
    (q.loss_nn hx (q.ordinary_final (mem_inter.mp hu).2))
  rw [add_mul,add_mul,one_mul] at h
  split at h <;> simp_all only [one_mul,zero_mul,ite_true,ite_false]

theorem held_debit (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (hu : U ∈ J ∩ q.ordinary) :
    testMass x U (A.held U) ≤
      A.testCharge G U + q.loss U + (if q.complex J then q.loss U else 0) +
      A.beyond group main U + q.extra U - A.bypassShare G D U +
      (Column.f:ℝ)*(A.grouped group U).card := by
  have he : testMass x U (A.held U) =
      testMass x U (A.tests U) + testMass x U (A.untested U) := by
    rw [testMass,testMass,testMass,tests,untested,sum_inter_add_sum_sdiff]
  linarith only [he,A.test_debit G D hx hq hj hu,A.untested_debit group main hx hq hj hu,
    A.incidence_bound hx hj hu,A.increment_capacity hj hu]

end Reservations.Bands.Region.Schedule.HeavyDirections
