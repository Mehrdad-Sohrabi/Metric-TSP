import Reservations.PathOrientedBlock

/-!
# Section 6.4, the prescription charge for premiums

The grouped f allowance occurs in the covering deficit. The path price
instead uses the unused LP premiums of omitted edges. To separate those
payments, discount each grouped deficit by f, truncating at zero.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Residual
set_option maxHeartbeats 2400000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  {q : Schedule R R.children} {H T : Labels q.final.card} {J : Finset (Piece n)}
  {U V : Piece n}

namespace HeavyDirections
variable (A : q.HeavyDirections J H T) (group main : Piece n → Finset (Piece n))

def effective (U V) := if V ∈ A.grouped group U then
  max 0 (face x U V - (Column.f:ℝ)) else face x U V

def debit (U V) := A.effective group U V - q.loss U - surcharge x V

theorem group_debit (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (hu : U ∈ J ∩ q.ordinary) (hv : V ∈ A.grouped group U) :
    A.debit group U V ≤ 0 := by
  rw [debit,effective,ite_eq_left hv,sub_nonpos,sub_le_iff_le_add]
  have hh := q.raw_deficit hx hq hj hu (A.held_sub U (mem_sdiff.mp (mem_inter.mp hv).1).1)
  exact max_le (add_nonneg (surcharge_nn _) (q.loss_nn hx (q.ordinary_final
    (mem_inter.mp hu).2))) (by linarith only [hh])

theorem rest_debit (hv : V ∈ A.rest group U) :
    A.debit group U V ≤ difference q U V := by
  have hh : V ∉ A.grouped group U := fun h => (mem_sdiff.mp hv).2 (mem_inter.mp h).2
  rw [debit,effective,ite_eq_right hh,difference,reduced]
  linarith only [le_max_right 0 (face x U V - surcharge x V)]

theorem discounted_total (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (hu : U ∈ J ∩ q.ordinary) :
    (∑ V ∈ A.untested U, A.debit group U V) ≤ A.beyond group main U := by
  have hh : (∑ V ∈ A.grouped group U, A.debit group U V) ≤ 0 :=
    sum_nonpos fun _ hv => A.group_debit group hx hq hj hu hv
  have hr : (∑ V ∈ A.rest group U, A.debit group U V) ≤
      ∑ V ∈ A.rest group U, difference q U V := sum_le_sum fun _ hv => A.rest_debit group hv
  rw [← sum_inter_add_sum_sdiff (A.untested U) (group U)]
  refine (add_le_add hh hr).trans ?_
  rw [zero_add,beyond,pending,← sum_inter_add_sum_sdiff (A.rest group U) (main U)]
  exact add_le_add (A.reduced_multi hx hq hj hu (inter_subset_left.trans sdiff_subset))
    (le_max_right _ _)

theorem effective_total (G : Edges n) (D : Finset (Piece n)) (hx : x ∈ subtourLP n)
    (hq : q.Full) (hj : J ∈ q.cyclic) (hu : U ∈ J ∩ q.ordinary) :
    (∑ V ∈ A.held U, A.effective group U V) ≤
      A.testCharge G U + q.loss U + (if q.complex J then q.loss U else 0) +
      A.beyond group main U + q.extra U - A.bypassShare G D U := by
  have ht : (∑ V ∈ A.tests U, A.effective group U V) = testMass x U (A.tests U) := by
    refine sum_congr rfl fun V hv => ite_eq_right (fun h => ?_)
    exact (mem_sdiff.mp (mem_inter.mp h).1).2 (mem_inter.mp hv).2
  have hh := A.discounted_total group main hx hq hj hu
  rw [show (∑ V ∈ A.untested U, A.debit group U V) =
      (∑ V ∈ A.untested U, A.effective group U V) -
       (A.untested U).card*q.loss U - (∑ V ∈ A.untested U, surcharge x V) from by
        simp only [debit,sum_sub_distrib,sum_const,nsmul_eq_mul]] at hh
  have he : (∑ V ∈ A.held U, A.effective group U V) =
      (∑ V ∈ A.tests U, A.effective group U V) + ∑ V ∈ A.untested U, A.effective group U V :=
    (sum_inter_add_sum_sdiff _ (A.chosen U) _).symm
  linarith only [he,ht,hh,A.test_debit G D hx hq hj hu,A.increment_capacity hj hu,
    A.incidence_bound hx hj hu]

end HeavyDirections

namespace OrientedBlock
variable (B : q.OrientedBlock J H T) (G : Edges n)

def groupEdges := H.filter fun e => B.dirs.peer e ∈ B.dirs.grouped B.group (B.dirs.owner e)

def effective (e : Label q.final.card) :=
  B.dirs.effective B.group (B.dirs.owner e) (B.dirs.peer e)

theorem discounted_block (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic) :
    (∑ e ∈ H, B.effective e) ≤
      (B.bill G).net + q.blockLosses J + q.hardLoss J + q.overcharge J := by
  have hh := sum_le_sum (s := J ∩ q.ordinary) fun _ hu =>
    B.dirs.effective_total B.group B.main G B.bypass hx hq hj hu
  have hm : (∑ U ∈ J ∩ q.ordinary, if q.complex J then q.loss U else 0) ≤ q.hardLoss J := by
    by_cases h : q.complex J
    · have e : J ∩ q.complexChildren = J ∩ q.ordinary := by
        refine Subset.antisymm (inter_subset_inter Subset.rfl (filter_subset _ _)) ?_
        intro U hu
        obtain ⟨hu,ho⟩ := mem_inter.mp hu
        exact mem_inter.mpr ⟨hu,mem_filter.mpr ⟨ho,J,hj,h,hu⟩⟩
      simp only [hardLoss,e,ite_eq_left h,le_refl]
    simp only [ite_eq_right h,sum_const_zero]
    exact q.hard_nn hx J
  simp only [sum_add_distrib,sum_sub_distrib] at hh
  rw [B.dirs.sum_held] at hh
  rw [TestBill.net,B.shared_total G hx hj,blockLosses,overcharge]
  simp only [bill,effective]
  linarith only [hh,hm]

end OrientedBlock
end Reservations.Bands.Region.Schedule
