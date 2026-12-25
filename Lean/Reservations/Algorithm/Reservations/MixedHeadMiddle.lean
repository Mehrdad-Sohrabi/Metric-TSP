import Reservations.MixedHeadPoles
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Further local comparisons for the selected tariff
On a surviving parent above y and below 0.4, full mixing reduces
the candidate credit to the target surcharge. For a removed parent
through y + 0.0735, half mixing pays half the candidate term at
the displayed average of regional prices.
-/
noncomputable section
namespace Reservations.Laminar.HeadT1
open Finset TSPGap RecursiveTSP Bands Bands.Schedules Grid Column HeadPole HeadTripod
open Exterior.Controls.Region (Stage mixedBill mixedExtra phiBill φ phi_eq regionPrice_eq_curve)
open scoped Classical
set_option maxHeartbeats 3500000
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {T : Finset (Label (n+1))}
variable (hn : 0 < n+1) (C : ChildTrees d) {hx : x ∈ subtourLP (n+1)} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label (n+1))} (hK : IsKruskal (-c) K₀)
  (P : d.Region)
local notation "𝕣" => Fin.last n
local notation "𝕄" => lossCell hn C L hc hK (T := T) 𝕣 P
local notation "E" => Grid.excess x P.P

theorem remaining_middle {e : ℝ} (hy : (y:ℝ) < e) (hu : e < 0.4) :
    remainingPrice e = (cStar:ℝ)*mixedBill e := by
  have hn : ¬ e ≤ 0.020 := not_le.mpr ((by norm_num [y] : (0.020:ℝ) < y).trans hy)
  have nh := not_le.mpr hy
  rw [remainingPrice,Child.exterior,ite_eq_right nh,ite_eq_left hu,Child.phiBase,
    mixedBill,ite_eq_right hn,ite_eq_right nh,regionPrice_eq_curve,phi_eq]
  have h : (chi:ℝ)*mu = 1 := by norm_num [chi,mu,rho]
  rw [← mul_assoc,← mul_assoc,mul_comm (mu:ℝ),mul_assoc (cStar:ℝ),
    mul_comm (mu:ℝ),h,mul_one]

theorem best_middle (hr : 𝕣 ∉ P.P) (hs : P.P ∉ L.removals)
    (hy : (y:ℝ) < E) (hu : E < 0.4) :
    priceChange L (bestSplit L) P ≤
      (cStar:ℝ)*L.mixedTargets P - headCoeff * candidateD L P := by
  have hp : eligibleRegion P := ⟨hr,hu.trans (by norm_num)⟩
  have ha : admitted P .full := ⟨fun _ => hu.le,fun nh => (nh hp).elim⟩
  refine (best_le L P .full ha).trans ?_
  have hc : ¬ E ≤ 0.24 := not_le.mpr ((by norm_num [y] : (0.24:ℝ) < y).trans hy)
  simp only [offer,priceChange,tariffBase,Stage.Split.penalty,Stage.Split.fraction,
    add_zero,one_mul,outside_eq,mixedRoom,ite_eq_right hs,remaining_middle hy hu]
  rw [mixedExtra,ite_eq_right hc,ite_eq_right (not_le.mpr hy)]
  exact le_of_eq (by ring)

theorem mixed_middle_le (hr : 𝕣 ∉ P.P) (hs : P.P ∉ L.removals)
    (hy : (y:ℝ) < E) (hu : E < 0.4) :
    mixedDue hn C L hc hK (T := T) P ≤
      headCoeff * (𝕄).poleAmount (edgeGraph (C.tree P)) (poleFee P) -
        savings L P + (cStar:ℝ)*L.mixedTargets P := by
  have hd : Child.distribution E = 1 := by
    rw [Child.distribution,min_eq_left]
    norm_num [y] at hy
    linarith only [hy]
  rw [mixedDue,ite_eq_right hr,poleDue,hd]
  linarith only [best_middle L P hr hs hy hu]

theorem best_half (hr : 𝕣 ∉ P.P) (hs : P.P ∈ L.removals) (hu : E ≤ (y:ℝ)+0.0735) :
    priceChange L (bestSplit L) P + headCoeff * candidateD L P / 2 + (cQ:ℝ)*phiBill E ≤
      ((cStar:ℝ)*mixedBill E + (cQ:ℝ)*φ*E) / 2 := by
  have hp : eligibleRegion P := ⟨hr,hu.trans_lt (by norm_num [y])⟩
  have ha : admitted P .half := ⟨fun _ => hu,fun nh => (nh hp).elim⟩
  have h := best_le L P .half ha
  simp only [offer,priceChange,tariffBase,Stage.Split.penalty,Stage.Split.fraction,
    add_zero,outside_eq,mixedRoom,ite_eq_left hs] at h ⊢
  linarith only [h]

end Reservations.Laminar.HeadT1
#print axioms Reservations.Laminar.HeadT1.mixed_middle_le
#print axioms Reservations.Laminar.HeadT1.best_half
