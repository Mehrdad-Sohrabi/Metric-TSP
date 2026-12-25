import Reservations.CloudWallRevenue

/-! The unrestricted selective tariff pays the mixed demand, with a
credit in the upper part of the middle interval. -/
noncomputable section
namespace Reservations.Exterior.Controls.Region.Stage
open Finset TSPGap RecursiveTSP.Pricing Exchange Trees Score Trees.Count Trees.RegionList
open scoped Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 4000
variable {n : ℕ} {x c : Vec (n+1)} {D : Finset (Shore (n+1))}
    {P U : Shore n} (L : RegionList c x D) (hx : x ∈ subtourLP (n+1))
    (ν : TreeDist n (internal x))

include hx in
theorem upper_gap (h : eligible L P) (he : 0.312 ≤ excess x P) (hi : excess x P ≤ 0.4) :
    gapL L P ≤ 0.13*(excess x P-0.31) := by
  let S := listAt L P
  let F := S.filter fun U => 0.45 < share P x U
  have big : (F.card:ℝ)*0.45 ≤ ∑ U ∈ F, share P x U := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun U hu => (mem_filter.mp hu).2.le
  have cap := (sum_le_sum_of_subset_of_nonneg (show F ⊆ S from filter_subset _ _)
    (fun U _ _ => show 0 ≤ share P x U from pairSum_nonneg hx.1 _ _)).trans (all_shares L hx h.1)
  have few : F.card ≤ 5 := by
    by_contra! many
    have a : (6:ℝ) ≤ F.card := by exact_mod_cast (show 6 ≤ F.card by omega)
    linarith only [a,big,cap,hi]
  have sub : F ⊆ S := filter_subset _ _
  have eq : gapL L P = ∑ U ∈ F, lossL .combined (share P x U) (excess x P) := by
    refine (sum_subset sub ?_).symm
    intro U hu hU
    have small : share P x U ≤ 0.45 :=
      le_of_not_gt fun b => hU (mem_filter.mpr ⟨hu,b⟩)
    simp [lossL,charge,chargeL,Stage.mix,small]
  rw [eq]
  have floor : 0 ≤ excess x P-0.31 := by linarith only [he]
  calc
    _ ≤ ∑ _U ∈ F, (0.026*(excess x P-0.31)) := by
      refine sum_le_sum fun U _ => ?_
      rw [lossL,max_eq_right floor]
      exact mul_le_mul_of_nonneg_right (charge_bounds _ _).2 floor
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,← mul_assoc]
      have bound : (F.card:ℝ) ≤ 5 := by exact_mod_cast few
      exact mul_le_mul_of_nonneg_right (by linarith only [bound]) floor

theorem upper_quote (hν : IsMaxEntropyLimit ν) (h : eligible L P)
    (hP : P.Nonempty) (hp : 0 < ν.probEvent (InducesTreeOn P))
    (he : 0.312 ≤ excess x P) (hi : excess x P ≤ 0.4) {z : ℝ}
    (hz : z ≤ 0.266) (small : demandAt L .combined P ≤ excess x P + 2*z)
    (off : Shore n → Prop)
    (large : ∀ U ∈ listAt L P, ¬off U → 0.70 ≤ share P x U)
    {loss : ℝ} (nn : 0 ≤ loss) (cap : loss ≤ excess x P/2)
    (paid : ∑ U ∈ (listAt L P).filter off, (share P x U - prob hx ν P hp U) ≤ loss) :
    let E := excess x P
    demandAt L .combined P + retainedGain E z loss ≤
      (Column.r0:ℝ)*(3/4*cr .mixed*scoreAt L hx ν .combined P hp) +
        mixedBill E + added L P + tollAt L true P := by
  have t : threshold (Column.r0:ℝ) ≤ excess x P := mix_threshold.2.1.trans (by linarith)
  exact retained_quote he hi hz small cap (toll_nn L hx h true) (added_bounds L hx h.1).1
    (above_gap L hx ν hν h hi t).1 (upper_gap L hx h he hi)
    (shared_payment L hx ν hν h hP hp hi (by linarith only [hi,small,hz]) off large nn paid)

end Reservations.Exterior.Controls.Region.Stage
#print axioms Reservations.Exterior.Controls.Region.Stage.upper_quote
