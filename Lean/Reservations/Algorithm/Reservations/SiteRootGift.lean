import Reservations.SiteRootReserve
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# The unused local allowance at a surviving root child above four
There is no live continuation at its parent. Retaining the saved
continuation in the very same child calculation gives the large
excess term in the last branch of Lemma head:joint.
-/
noncomputable section
namespace Reservations.Laminar.HeadSite
open TSPGap RecursiveTSP Finset Classical Grid Column Bands Bands.Region.Schedule HeadT1 HeadPole
set_option maxHeartbeats 4000000
set_option maxRecDepth 5900
variable {n : ℕ} {c x : Vec n} {d : Bands c x}
  (root : Fin n) (P : d.Region)

def rootTail (x : Vec n) (root : Fin n) (U : Piece n) :=
  if root ∈ U ∧ 4 < Grid.excess x U then (gamma:ℝ)*(Grid.excess x U/2-1) else 0

def shift (U : Piece n) :=
  P.outer U * Child.distribution (min (Grid.excess x P.P) (Grid.excess x U))

def noFlow (U : Piece n) :=
  if root ∈ U then contCoeff * shift P U else 0

def tailSpare (U : Piece n) :=
  rootTail x root U - noFlow root P U

theorem shift_nn (hx : x ∈ subtourLP n) {U : Piece n} (hU : U ∈ P.children) :
    0 ≤ shift P U := by
  have hr : 0 ≤ Grid.excess x U := by
    rw [child_excess_eq P hU]
    exact P.child_excess hx hU
  exact mul_nonneg (P.outer_nn hx U) (F_nn (le_min (parent_excess_nn P hx) hr))

theorem big_root_price {r : ℝ} (hr : 4 < r) :
    (R:ℝ) + headCoeff/2 + (gamma:ℝ)*(r/2-1) ≤
      (R:ℝ)+(gamma:ℝ)*((mu:ℝ)*r/2+rho) := by
  have h : (mu:ℝ)/2+(r/2-1) ≤ (mu:ℝ)*r/2+rho := by
    norm_num [mu,rho]
    linarith only [hr]
  unfold headCoeff
  linarith only [mul_le_mul_of_nonneg_left h gamma_nn]

theorem root_trade {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} (root : Fin (n+1)) (P : d.Region) (hx : x ∈ subtourLP (n+1)) {U : Piece (n+1)} (hU : U ∈ P.children) :
    (cStar:ℝ) * deductions (Grid.excess x U) (P.outer U) + jointDue P U +
      tailSpare root P U ≤ Child.joint (Grid.excess x U) := by
  have hn := shift_nn P hx hU
  by_cases hr : root ∈ U ∧ 4 < Grid.excess x U
  swap
  · have hb : tailSpare root P U ≤ 0 := by
      rw [tailSpare,rootTail,ite_eq_right hr,sub_nonpos,noFlow]
      split
      · exact mul_nonneg cont_nn hn
      exact le_rfl
    have h := child_joint P hx hU
    unfold nonpath at h
    unfold jointDue
    dsimp only at h ⊢
    linarith only [h,hb]
  have hb := P.outer_nn hx U
  have h4 := hr.2
  have h2 : ¬ Grid.excess x U ≤ 2 := by linarith only [h4]
  have hy : ¬ Grid.excess x U ≤ (y:ℝ) := by norm_num [y]; linarith only [h4]
  have hallow : allowance P U - reserveFee P U ≤ 1 := by
    unfold Bands.Region.Schedule.allowance reserveFee
    rw [← child_excess_eq P hU,ite_eq_right hy]
    rw [ite_eq_right hy]
    split
    · linarith only [le_min zero_le_one hb]
    rw [sub_zero]
    exact max_le (by linarith only [hb]) zero_le_one
  have hs : supplement (Grid.excess x P.P) (Grid.excess x U) (P.outer U) (articulation P U) *
      Child.distribution (Grid.excess x P.P) ≤ 1/2 := by
    rw [supplement]
    split
    · norm_num
    exact (mul_le_of_le_one_right (le_min hb (by norm_num)) (F_le _)).trans (min_le_right _ _)
  unfold jointDue
  dsimp only
  rw [deductions,ite_eq_right hy,saved,ite_eq_right (fun h => h2 h.2),
    tailSpare,rootTail,ite_eq_left hr,noFlow,ite_eq_left hr.1,shift,Child.joint,
    ite_eq_right hy,ite_eq_right h4.not_ge]
  linarith only [mul_le_mul_of_nonneg_left hallow price_nn,
    mul_le_mul_of_nonneg_left hs head_nn,big_root_price h4]

end Reservations.Laminar.HeadSite
#print axioms Reservations.Laminar.HeadSite.root_trade
