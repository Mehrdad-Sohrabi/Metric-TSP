import CloudSecondFacts
import CloudAwardFresh
import CloudCoverFairFloor
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The empirical selection prices follow from local identities of the retained distribution. -/
noncomputable section
namespace Reservations.Paper.Fair.Search
open Finset Selection Selection.System TSPGap Parity DirectedLP SignedJoin
open scoped Classical
set_option maxHeartbeats 1700000
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false

namespace Select

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {C : Source D} {μ : Mean J A}

def price (C : Source D) (z : Outcome J A) (a : A) :=
  selectionPrice (D.LR (C.rule z) z.x z.s D.n) z.x a

namespace FairLaw
variable (H : FairLaw C μ)
include H

theorem price_eq {a : A} (h : μ (fun z => miss a z.x) = 1/2) :
    μ (fun z => price C z a) =
    7/12 - (2/3)*μ (fun z => miss a z.x * ind (C.inSpan z a)) := by
  have e (z : Outcome J A) : price C z a =
      1/2 + miss a z.x / 6 - (2/3) * (miss a z.x * ind (C.inSpan z a)) := by
    rw [← mul_assoc]
    unfold price selectionPrice miss ind Source.inSpan FallsR
    dsimp only
    congr 5
  simp only [e,H.sub,H.add,H.div,H.mul,H.unit,h]
  ring

theorem fresh_value {k : ℕ} {a : A} (hk : k < D.n) (ht : D.Top k a) (ha : Short D 1 a) :
    μ (fun z => miss a z.x) = 1/2 := by
  have h := H.fresh_draw ht hk (ha.mono (by decide)) (Knows.const C _ 1) (by decide)
    (fun _ => rfl)
  simpa only [mul_one,H.unit] using h

theorem price_mark (g : D.Regular) (j : J) :
    μ (fun z => price C z (D.mark j)) = 7/12 - C.collapse μ j / 3 := by
  rw [H.price_eq (H.fresh_mark g j),Source.collapse]
  ring

theorem price_slot (j : J) (b : Bool) :
    μ (fun z => price C z (D.value j b)) = 1/2 + (2*C.collapse μ j+C.gain μ j b)/12 := by
  rw [H.price_eq (H.fresh_value (D.bound j) (D.top j b) (Short.value D j b)),
    H.fresh_pick (D.top j b) (D.bound j) ((Short.value D j b).mono (by decide)) le_rfl b,
    Source.gain]
  ring

theorem price_unowned {i : I} {k : ℕ} (hk : k < D.n) (ht : D.Top k (D.raw i))
    (ho : D.owner k = none) : μ (fun z => price C z (D.raw i)) = 7/12 := by
  rw [H.price_eq (H.fresh_value hk ht (Short.raw D _))]
  have hz (z : Outcome J A) : ind (C.inSpan z (D.raw i)) = 0 := by
    simp [Source.inSpan,ind,D.outsideR _ _ _ ht ho]
  simp only [hz,mul_zero,H.unit,sub_zero]

theorem collapse_nonneg (j : J) : 0 ≤ C.collapse μ j :=
  mul_nonneg (by norm_num) (H.nonneg (fun _ => mul_nonneg (by unfold miss ind; split <;> norm_num)
    (by unfold ind; split <;> norm_num)))

theorem picked_nonneg (j : J) (b : Bool) : 0 ≤ C.picked μ j b :=
  H.nonneg (fun _ => by unfold ind; split <;> norm_num)

theorem slot_bound (j : J) (b : Bool) (v : ℝ) {g : ℝ} (hg : g ≤ C.gain μ j b) :
    floorSlot v (C.collapse μ j) g ≤ v*μ (fun z => price C z (D.value j b)) := by
  rw [H.price_slot,floorSlot]
  by_cases hv : 0 ≤ v
  · rw [max_eq_left hv,min_eq_right hv,zero_mul,add_zero]
    exact mul_le_mul_of_nonneg_left (by linarith only [hg]) hv
  have hn := le_of_not_ge hv
  rw [max_eq_right hn,min_eq_left hn,zero_mul,zero_add]
  apply mul_le_mul_of_nonpos_left _ hn
  rw [Source.gain]
  linarith only [H.picked_nonneg j b]

theorem owner_bound (g : D.Regular) {a : (C.δ.scan C.hh).Allocation}
    (hc : ComparisonFacts C μ a) (j : J) (m r t : ℝ) :
    secondFloor m r t (lossCap a j) (gainMin a j) ≤ m*μ (fun z => price C z (D.mark j)) +
      r*μ (fun z => price C z (D.value j true)) + t*μ (fun z => price C z (D.value j false)) := by
  rw [H.price_mark g]
  have b : (m-(max r 0+max t 0)/2)*C.collapse μ j ≤
      max (m-(max r 0+max t 0)/2) 0 * lossCap a j :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (H.collapse_nonneg j)).trans
      (mul_le_mul_of_nonneg_left (hc.loss j) (le_max_right _ _))
  have u := H.slot_bound j true r (hc.gain j true)
  have v := H.slot_bound j false t (hc.gain j false)
  unfold floorSlot at u v
  unfold secondFloor
  linarith only [b,u,v]

theorem price_floor [Fintype I] (g : D.Regular) {a : (C.δ.scan C.hh).Allocation}
    (hc : ComparisonFacts C μ a) {u : I → ℝ} (hu : D.UnmarkedSupport u)
    (r t m : J → ℝ) :
    floorPrice a u r t m ≤ μ (fun z => D.evaluation u r t m (price C z)) := by
  unfold evaluation floorPrice
  rw [H.add,H.sum,H.sum]
  apply add_le_add
  · refine sum_le_sum (fun i _ => ?_)
    by_cases h : u i = 0
    · simp only [H.unit,h,zero_mul,le_refl]
    obtain ⟨k,hk,ht,ho⟩ := hu i h
    rw [H.mul,H.price_unowned hk ht ho]
  refine sum_le_sum (fun j _ => ?_)
  simp only [H.add,H.mul]
  exact H.owner_bound g hc j _ _ _

end FairLaw
end Select
end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.Select.FairLaw.price_floor
