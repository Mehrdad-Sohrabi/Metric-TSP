import Reservations.HeadT1Removed
import Reservations.HeadT1Root
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Proposition head:sum after transferring the regional member bills
The two sums over grid members now have the same index. The outstanding
quantity after the transfer is the difference
between the actual chain losses and the available local prices, less the
first-drop and score allowances.
-/
noncomputable section
namespace Reservations.Laminar.HeadT1
open TSPGap RecursiveTSP Finset Classical Column Grid Bands.Schedules Assembly
open Exterior.Controls.Region (phiBill)
set_option maxHeartbeats 3800000
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (hc : IsMetric c) (L : d.Schedules hx)

theorem paper_memberBill :
    (Column.cQ:ℝ)*L.paperTotal + (∑ U ∈ members c, gapAt hc L U) ≤
      Grid.bill hc d.u L.removals (fun U => Child.exterior (Grid.excess x U) +
        Child.tollTerm (Grid.excess x U)) +
      atSites L (memberBill L) +
      (Ggap:ℝ)*skippedExcess hc x d.u +
      (Column.cQ:ℝ)*∑ R : d.Region, R.price*L.smallPart R := by
  have hp := grid_memberBill hc L
  have ht := L.tolls_fit_all hc
  have hb : Grid.bill hc d.u L.removals (fun U => Child.exterior (Grid.excess x U) +
      Child.tollTerm (Grid.excess x U)) =
      Grid.bill hc d.u L.removals (fun U => Child.exterior (Grid.excess x U)) +
      Grid.bill hc d.u L.removals (fun U => Child.tollTerm (Grid.excess x U)) := by
    unfold Grid.bill
    rw [← sum_add_distrib]
    exact sum_congr rfl fun U _ => by ring
  have hsum : (Column.cQ:ℝ)*L.paperTotal =
      (Column.cQ:ℝ)*∑ R : d.Region, R.price*phiBill (Grid.excess x R.P) +
      (Column.cQ:ℝ)*∑ R : d.Region, R.price*L.tollPart R +
      (Column.cQ:ℝ)*∑ R : d.Region, R.price*L.smallPart R := by
    unfold paperTotal paperBill
    simp only [childToll_split]
    rw [← mul_add,← mul_add,← sum_add_distrib,← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun R _ => by ring
  rw [hsum,hb]
  linarith only [hp,ht]

end Reservations.Laminar.HeadT1

namespace Reservations.Review.Initial
open TSPGap RecursiveTSP Assembly Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed
set_option maxHeartbeats 3500000

variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
variable {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
  (C : ChildTrees (ProjectionBound.band c x s hs))
  {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀) (hn2 : 2 ≤ n+1)

local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx
local notation "𝕣" => Fin.last n

/-- Matched local payments, including the removed-cell case of §8.8. -/
def headRoom (U : Finset (Fin (n+1))) : ℝ :=
  if U ∈ (𝕃).removals then HeadT1.removedGap (skipped hc (𝔇).u U) (Grid.excess x U)
  else cellRoom (s := s) (hs := hs) hc hx U

theorem headRoom_total :
    ∑ U ∈ members c, headRoom (s := s) (hs := hs) hc hx U ≤
      Grid.bill hc (𝔇).u (𝕃).removals (localRoom (c := c) (s := s) (hs := hs) hx) +
      (∑ U ∈ members c, HeadT1.gapAt hc 𝕃 U) := by
  have h := cellRoom_total (s := s) (hs := hs) hc hx
  have he : (∑ U ∈ members c, headRoom (s := s) (hs := hs) hc hx U) +
      HeadT1.gaps hc x (𝔇).u =
      (∑ U ∈ members c, cellRoom (s := s) (hs := hs) hc hx U) +
      (∑ U ∈ members c, HeadT1.gapAt hc 𝕃 U) := by
    rw [HeadT1.gaps,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun U _ => ?_
    by_cases hm : U ∈ (𝕃).removals
    · have ha : U ∉ Grid.active hc (𝔇).u (𝕃).removals :=
        fun hh => (mem_filter.mp hh).2.1 hm
      simp only [headRoom,HeadT1.gapAt,ite_eq_left hm,cellRoom,ite_eq_right ha]
      exact add_comm _ _
    rw [headRoom,HeadT1.gapAt,ite_eq_right hm,ite_eq_right hm]
  linarith only [h,he]

def headBalance (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin (n+1)) → ℝ)
    (β : ℝ) : ℝ :=
    (∑ U ∈ members c, ((gamma:ℝ)*memberLoss hc hx C ht W U -
      headRoom (s := s) (hs := hs) hc hx U)) -
    ((mu:ℝ)*gamma*(𝕃).exterior + (poleCost:ℝ)*(3/2-β+precision))

/-- The exact §8 charge, net of its member bills. Chain weights are arbitrary. -/
theorem charge_sub_memberBill
    (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin (n+1)) → ℝ) (β : ℝ) :
    charge hc hx C ht hn2 β - atSites 𝕃 (memberBill 𝕃) ≤ headBalance hc hx C ht W β := by
  have h₁ := (𝕃).plain_debit hc
  have h₂ := HeadT1.paper_memberBill hc 𝕃
  have h₃ := headRoom_total (s := s) (hs := hs) hc hx
  have h₄ := joint_local (s := s) (hs := hs) hc hx
  have h₅ := mul_le_mul_of_nonneg_left (mean_le_all hc hx C ht hn2 W) HeadPole.gamma_nn
  unfold charge headBalance
  rw [PricedHead.head_split hc 𝕃,sum_sub_distrib,← mul_sum,← losses_members hc hx C ht W]
  linarith only [h₁,h₂,h₃,h₄,h₅]

end Reservations.Review.Initial

#print axioms Reservations.Review.Initial.charge_sub_memberBill
