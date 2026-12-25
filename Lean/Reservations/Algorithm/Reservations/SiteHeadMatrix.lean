import Reservations.SiteHeadRows
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# The second-loss matrix of §8.4 for actual retained directions
The rows are the paid directions. Each share and kept amount is its
expected charge divided by the chance of discarding the parent. If
that chance is zero all incoming amounts vanish. The resulting loss
identity is exact, including the zero case.
-/
noncomputable section
namespace Reservations.Laminar.HeadSite
open HeadT1
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins Column
open scoped Classical
set_option maxRecDepth 5500
set_option maxHeartbeats 4350000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
variable (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)
  (root : Fin n) (P : d.Region)
local notation "𝔼" => everyEdge d hx
local notation "W" => siteWeights C L hc hK (T := T) root
local notation "I" => incoming hn C 𝔼 hc hK (T := T) W root P
local notation "K" => kept hn C 𝔼 hc hK (T := T) W root P
local notation "κ" => site_rowTake hn C L hc hK (T := T) root P
local notation "J" => site_rowShare hn C L hc hK (T := T) root P
local notation "F" => Child.distribution (Grid.excess x P.P)
local notation "𝕍" => HeadTripod.remaining L P

theorem site_take_nn (r : HeadTripod.Rows C) : 0 ≤ κ r :=
  site_row_nn hn C L hc hK root P r (fun i => shares_nn C 𝔼 hc hK root _ _ _)

theorem site_share_nn (r : HeadTripod.Rows C) (V : Finset (Fin n)) : 0 ≤ J r V :=
  site_row_nn hn C L hc hK root P r (fun i => shares_nn C 𝔼 hc hK root _ _ _)

theorem site_share_col (v : Fin P.children.card) :
    (∑ r, J r (P.kid v)/F) ≤ P.outer (P.kid v) := by
  rw [← sum_div,site_rowShare_sum]
  rcases (HeadPole.F_nn (HeadPole.parent_excess_nn P hx)).eq_or_lt with h|h
  · rw [← h,div_zero]
    exact P.outer_nn hx _
  exact (div_le_iff₀ h).mpr (HeadT1.incoming_le hn C 𝔼 hc hK W root P (P.kid_mem v))

def site_lossCell : HeadTripod.Cell (HeadTripod.Rows C) (Fin P.children.card) where
  live := univ
  rem := 𝕍
  e := Grid.excess x P.P
  b v := P.outer (P.kid v)
  share r v := J r (P.kid v)/F
  mass r := ∑ v ∈ 𝕍, J r (P.kid v)/F
  kept r := κ r / F
  nonneg r _ v _ := div_nonneg (site_share_nn hn C L hc hK root P r _)
    (HeadPole.F_nn (HeadPole.parent_excess_nn P hx))
  row _ _ := le_rfl
  col v _ := site_share_col hn C L hc hK root P v
  cut := (rem_sum L P P.outer).trans_le (final_outer L P)
  keep_nn r _ := div_nonneg (site_take_nn hn C L hc hK root P r)
    (HeadPole.F_nn (HeadPole.parent_excess_nn P hx))
  keep r _ v hv := div_le_div_of_nonneg_right
    (site_rowShare_le hn C L hc hK root P r (rem_child L P hv))
    (HeadPole.F_nn (HeadPole.parent_excess_nn P hx))

local notation "𝕄" => site_lossCell hn C L hc hK (T := T) root P

theorem site_loss_eq :
    site_secondCost hn C L hc hK (T := T) W root P = F * (𝕄).loss := by
  have he : (𝕄).loss = ((∑ V ∈ (L.localPlan P).final, I V) - K) / F := by
    change (∑ r, ((∑ v ∈ 𝕍, J r (P.kid v) / F) - κ r / F)) = _
    rw [sum_sub_distrib,sum_comm,← sum_div,site_rowTake_sum]
    simp_rw [← sum_div,site_rowShare_sum]
    rw [rem_sum L P I,sub_div]
  rw [he,site_secondCost]
  by_cases hf : F = 0
  · rw [hf,zero_mul,sub_eq_zero]
    refine le_antisymm ?_ (site_kept_le hn C L hc hK root P)
    have hz : K ≥ 0 := by
      rw [← site_rowTake_sum]
      exact sum_nonneg fun r _ => site_take_nn hn C L hc hK root P r
    refine le_trans (sum_nonpos fun V hv => ?_) hz
    exact (HeadT1.incoming_le hn C 𝔼 hc hK W root P ((L.localPlan P).final_sub hv)).trans_eq
      (by rw [hf,mul_zero])
  exact (mul_div_cancel₀ _ hf).symm

end Reservations.Laminar.HeadSite
#print axioms Reservations.Laminar.HeadSite.site_loss_eq
