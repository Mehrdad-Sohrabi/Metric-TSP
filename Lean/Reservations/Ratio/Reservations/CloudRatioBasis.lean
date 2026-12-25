import Reservations.CloudLayerThreeOne
import Reservations.CloudLayerThreeSharp
import Reservations.CloudLayerThreeRank
import Reservations.CloudDensityCredit
import Reservations.CloudKruskalTotals
import Reservations.CloudKruskalSelect

/-! # Paying for the rank of the active strings by one forest exchange -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {U V W : Piece n}
  {H T F : Labels q.final.card} {S : q.PriceSeed} {B : q.BlockTrees}

namespace RimSelection
variable (L : q.RimSelection J T)

theorem rank_fee (hx : x ∈ subtourLP n) (hq : q.Full) (hj : q.relevant J)
    (h : q.First H J) (t : Forest T (q.blockEdges J)) (hk : H ⊆ T) :
    let l := ((q.circuit J).liveStrings H).card
    ∃ F, Forest F (q.heavyPool J) ∧ L.base ∪ L.fixed ⊆ F ∧
      2*(Column.f:ℝ)*q.cycles J ≤
        (0.093*(l:ℝ) - (if l=1 then 0.01513 else 0)) +
        q.cutCredit J + qE*(q.circuit J).insideLoss +
        (∑ e ∈ L.E, L.activeMiddle e) + ∑ e ∈ (L.E \ F) ∪ L.fixed, L.activeM e := by
  intro l
  have eq : rank L.base L.active = (l:ℝ) := L.active_rank hj h t hk
  have mid : 0 ≤ ∑ e ∈ L.E, L.activeMiddle e :=
    sum_nonneg fun e he => ite_nonneg (L.middle_nn hx hj he) le_rfl
  have wi_le : wi ≤ (1:ℝ) := by exact_mod_cast Paths.Price.parallel.1
  have bound := mul_le_mul_of_nonneg_right (weight_limits.2.1.trans wi_le) mid
  have losses : (∑ e ∈ L.E, L.activeX e) ≤ (q.circuit J).insideLoss := by
    change _ ≤ ∑ U ∈ (q.circuit J).interior, q.loss U
    linarith only [mid,L.active_losses hj]
  have cap := mul_le_mul_of_nonneg_left losses qe_nonneg
  by_cases he : l = 1
  · rw [he,Nat.cast_one] at eq ⊢
    obtain ⟨C,F,f,keep,paid⟩ := L.rank_one_payment hx hj h t hk eq
    refine ⟨F,f,keep,?_⟩
    have fee : Paths.Density.oneFee (q.cycles J) ≤ 0.07787 := by
      unfold Paths.Density.oneFee
      split <;> linarith only [Nat.cast_nonneg (α:=ℝ) (q.cycles J)]
    rw [if_pos rfl]
    linarith only [paid,fee,cap,bound,C.credit hx hq hj.1]
  obtain ⟨C,F,f,keep,paid⟩ := L.sharp_active_payment hx hj h t hk
  refine ⟨F,f,keep,?_⟩
  rw [if_neg he]
  rw [eq] at paid
  linarith only [paid,cap,bound,C.credit hx hq hj.1]

end RimSelection
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.RimSelection.rank_fee
