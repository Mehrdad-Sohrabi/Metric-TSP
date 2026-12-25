import Reservations.PathNetPressure

/-!
# Actual incidence consumption
An ordinary vertex uses one slot for all tests, and one for each untested
edge. Counting a second slot only when used preserves the unused terms
in the covering-tree comparison.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees
set_option maxHeartbeats 2500000
set_option maxRecDepth 7200
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)}
  {H T : Labels q.final.card} {U : Piece n} {S : q.PriceSeed} {B : q.BlockTrees}

namespace HeavyDirections
variable (A : q.HeavyDirections J H T)

/-- Signed incidence in excess of one allowance at each vertex. -/
def spent (U : Piece n) := (A.testSlot U + ((A.untested U).card:ℝ)-1)*q.loss U
def used := ∑ U ∈ J ∩ q.ordinary, A.spent U

theorem spent_le_loss (hx : x ∈ subtourLP n) (hj : J ∈ q.cyclic)
    (hu : U ∈ J ∩ q.ordinary) : A.spent U ≤ q.loss U := by
  have hn := q.loss_nn hx (q.ordinary_final (mem_inter.mp hu).2)
  refine mul_le_of_le_one_left hn ?_
  have h := A.slots hj hu
  split at h <;> linarith only [h]

theorem spent_le_untested (hx : x ∈ subtourLP n) (hu : U ∈ J ∩ q.ordinary) :
    A.spent U ≤ (Column.theta:ℝ)*(A.untested U).card := by
  have hn := q.loss_nn hx (q.ordinary_final (mem_inter.mp hu).2)
  have hl : q.loss U ≤ (Column.theta:ℝ) := (mem_filter.mp (mem_inter.mp hu).2).2.1
  rw [spent,mul_comm (Column.theta:ℝ)]
  refine (mul_le_mul_of_nonneg_right ?_ hn).trans
    (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _))
  unfold testSlot
  split <;> linarith

theorem spent_le_held (hx : x ∈ subtourLP n) (hj : J ∈ q.cyclic)
    (hu : U ∈ J ∩ q.ordinary) :
    2*A.spent U ≤ (Column.theta:ℝ)*(A.held U).card := by
  have hn := q.loss_nn hx (q.ordinary_final (mem_inter.mp hu).2)
  have hl : q.loss U ≤ (Column.theta:ℝ) := (mem_filter.mp (mem_inter.mp hu).2).2.1
  have hs : A.testSlot U ≤ (A.tests U).card := by
    rw [testSlot]
    split
    next h => exact_mod_cast card_pos.mpr h
    exact Nat.cast_nonneg _
  have he : ((A.tests U).card:ℝ) + (A.untested U).card = (A.held U).card := by
    exact_mod_cast card_inter_add_card_sdiff (A.held U) (A.chosen U)
  rw [spent,← mul_assoc,mul_comm (Column.theta:ℝ)]
  refine (mul_le_mul_of_nonneg_right ?_ hn).trans
    (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _))
  have ha := A.slots hj hu
  split at ha <;> linarith only [ha,hs,he]

theorem held_total : (∑ U ∈ J ∩ q.ordinary, ((A.held U).card:ℝ)) = H.card := by
  simpa only [sum_const,nsmul_eq_mul,mul_one] using A.sum_held (fun _ _ => (1:ℝ))

theorem used_le_held (hx : x ∈ subtourLP n) (hj : J ∈ q.cyclic) :
    2*A.used ≤ (Column.theta:ℝ)*H.card := by
  rw [used,← A.held_total,mul_sum,mul_sum]
  exact sum_le_sum fun _ hu => A.spent_le_held hx hj hu

theorem used_le_missed (hx : x ∈ subtourLP n) (hs : A.Saturated) :
    A.used ≤ (Column.theta:ℝ)*((H \ q.trialEdges T J).card:ℝ) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (A.missed hs) (by norm_num [Column.theta]))
  rw [mul_sum]
  exact sum_le_sum fun _ hu => A.spent_le_untested hx hu

theorem used_le_hard (hx : x ∈ subtourLP n) (hj : q.relevant J) :
    A.used ≤ q.hardLoss J := by
  have he : J ∩ q.complexChildren = J ∩ q.ordinary := by
    refine Subset.antisymm (inter_subset_inter Subset.rfl (filter_subset _ _)) ?_
    intro U hu
    obtain ⟨hu,ho⟩ := mem_inter.mp hu
    exact mem_inter.mpr ⟨hu,mem_filter.mpr ⟨ho,J,hj.1,hj.2.2,hu⟩⟩
  rw [hardLoss,he]
  exact sum_le_sum fun _ hu => A.spent_le_loss hx hj.1 hu

theorem held_consumption (group main : Piece n → Finset (Piece n)) (G : Edges n)
    (D : Finset (Piece n)) (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (hu : U ∈ J ∩ q.ordinary) :
    testMass x U (A.held U) ≤
      A.testCharge G U + q.loss U + A.spent U +
      A.beyond group main U + q.extra U - A.bypassShare G D U +
      (Column.f:ℝ)*(A.grouped group U).card := by
  have he : testMass x U (A.held U) =
      testMass x U (A.tests U) + testMass x U (A.untested U) := by
    rw [testMass,testMass,testMass,tests,untested,sum_inter_add_sum_sdiff]
  rw [spent]
  linarith only [he,A.test_debit G D hx hq hj hu,A.untested_debit group main hx hq hj hu,
    A.increment_capacity hj hu]

end HeavyDirections

theorem OrientedBlock.reprice_used (b : q.OrientedBlock J H T) (G : Edges n)
    (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic) :
    (∑ e ∈ H, (1-q.cap e)) ≤ (b.bill G).net + q.blockLosses J +
      b.dirs.used + q.overcharge J + (Column.f:ℝ)*(b.groupEdges.card:ℝ) := by
  have hh := sum_le_sum (s := J ∩ q.ordinary) fun _ hu =>
    b.dirs.held_consumption b.group b.main G b.bypass hx hq hj hu
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum] at hh
  rw [b.dirs.deficit_eq,TestBill.net,b.shared_total G hx hj,blockLosses,overcharge,
    HeavyDirections.used,bill]
  rw [b.dirs.count_groups b.group,show b.dirs.groupLinks b.group = b.groupEdges from rfl] at hh
  dsimp only
  linarith only [hh]

namespace PriceRun
variable (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n)

def secondUse (J : Finset (Piece n)) : ℝ :=
  if h : J ∈ q.cyclic then (A.blocks J h).dirs.used else 0

theorem unused_incidence (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic) :
    (Column.f:ℝ)*(2*q.skipSlots (B.heavy J) J - P.groupsAt A J) +
      q.hardLoss J - P.secondUse A J ≤ A.unused G J := by
  have h := (A.blocks J hj).reprice_used G hx hq hj
  rw [RegionalDirections.unused,RegionalDirections.blockBill,dite_eq_left hj,
    BlockTrees.prescribedLoss,groupsAt,dite_eq_left hj,secondUse,dite_eq_left hj]
  linarith only [h]

theorem second_le (hx : x ∈ subtourLP n) (hj : q.relevant J) :
    P.secondUse A J ≤ q.hardLoss J := by
  rw [secondUse,dite_eq_left hj.1]
  exact HeavyDirections.used_le_hard _ hx hj

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.unused_incidence
