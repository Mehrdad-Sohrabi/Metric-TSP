import Reservations.ProposalTodaySettlement
import Reservations.HeadTwo

/-!
# The width used in the two exceptional receipts

The geometric incoming quantity must dominate twice the lesser pole
shares. This uses the actual live rows of the two-pole system.
-/
noncomputable section
namespace Reservations.Laminar.HeadTripod.Cell
open Finset
open scoped Classical
variable {I V : Type*} (D : Cell I V)

theorem income_floor {v w : V} (hne : v ≠ w) (hv : v ∈ D.rem) (hw : w ∈ D.rem) :
    2*D.lesser v w ≤ ∑ i ∈ D.live, D.mass i := by
  have sub : ({v,w} : Finset V) ⊆ D.rem := insert_subset hv (singleton_subset_iff.mpr hw)
  rw [lesser,mul_sum]
  refine sum_le_sum fun i hi => ?_
  have h := (sum_le_sum_of_subset_of_nonneg (f := D.share i) sub
    (fun _ hj _ => D.nonneg i hi _ hj)).trans (D.row i hi)
  rw [sum_pair hne] at h
  linarith only [h,min_le_left (D.share i v) (D.share i w),
    min_le_right (D.share i v) (D.share i w)]

theorem width_income {v w : V} (hne : v ≠ w) (h : D.large = {v,w}) {a e : ℝ}
    (hin : (∑ i ∈ D.live, D.mass i) ≤ a) :
    2*(D.lesser v w - e/2)+e ≤ a := by
  have hv := D.large_sub (show v ∈ D.large by simp [h])
  have hw := D.large_sub (show w ∈ D.large by simp [h])
  linarith only [D.income_floor hne hv hw,hin]
end Reservations.Laminar.HeadTripod.Cell

namespace Reservations.Exterior.Proposals.Small.Survivor
open Column
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000

def Charged (e b t F I cost limit price bill : ℝ) :=
  ∃ r, 0 ≤ r ∧ r ≤ b ∧ b ≤ 1 ∧
    bill ≤ price*((b-r)*(F*t)+cost) ∧
    ∀ H p : ℝ, H ≤ limit → 3.5 ≤ p →
      b*max 0 (H-p*e) ≤ r*max 0 (I-p*e) + max 0 (H-I)

theorem charged {e u T t L b F I price bill : ℝ}
    (hc : Choice e b) (h : obstruction e u T b)
    (ht : 0 ≤ t) (hL : 0 ≤ L) (hf : 0 ≤ F) (hf' : F ≤ 1)
    (hi : 2*u+e ≤ I) (hp : 0 ≤ price)
    (hb : bill ≤ price*max 0 (b*(F*t)-(K:ℝ)*guaranteed e u T L t)) :
    (0.28 < u ∧ Charged e b t F I 0 0.5 price bill) ∨
      Charged e b t F I (1.26*L) 0.845 price bill := by
  have consume {cost limit : ℝ} (a : Cleared e u T t L b F cost limit) :
      Charged e b t F I cost limit price bill := by
    obtain ⟨r,hr,hpay,hcredit⟩ := a
    exact ⟨r,hr.1,hr.2.1,hr.2.2.1,hb.trans (mul_le_mul_of_nonneg_left hpay hp),
      fun H p => hcredit I H p hi⟩
  exact (clear hc h ht hL hf hf').imp (And.imp_right consume) consume

end Reservations.Exterior.Proposals.Small.Survivor
#print axioms Reservations.Laminar.HeadTripod.Cell.width_income
#print axioms Reservations.Exterior.Proposals.Small.Survivor.charged
