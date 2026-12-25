import Reservations.HeadDropRows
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
namespace Reservations.Laminar.HeadT1
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins Column
open scoped Classical
set_option maxHeartbeats 4350000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
variable (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)
  (root : Fin n) (P : d.Region)
local notation "W" => firstWeights C L hc hK (T := T) root
local notation "I" => incoming hn C L hc hK (T := T) W root P
local notation "K" => kept hn C L hc hK (T := T) W root P
local notation "κ" => rowTake hn C L hc hK (T := T) root P
local notation "J" => rowShare hn C L hc hK (T := T) root P
local notation "F" => Child.distribution (Grid.excess x P.P)
local notation "𝕍" => HeadTripod.remaining L P

theorem rem_child {i : Fin P.children.card} (hi : i ∈ 𝕍) :
    P.kid i ∈ (L.localPlan P).final :=
  (L.final_iff_not_removed (P.kid_mem i)).mpr (mem_filter.mp hi).2

theorem rem_sum (f : Finset (Fin n) → ℝ) :
    (∑ v ∈ 𝕍, f (P.kid v)) = ∑ U ∈ (L.localPlan P).final, f U := by
  have he : (𝕍).image P.kid = (L.localPlan P).final := by
    ext V
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact rem_child L P hi
    intro h
    have hv := (L.localPlan P).final_sub h
    obtain ⟨i,rfl⟩ := P.kid_onto hv
    exact mem_image.mpr ⟨i,mem_filter.mpr
      ⟨mem_univ _,(L.final_iff_not_removed hv).mp h⟩,rfl⟩
  rw [← he,sum_image P.kid_inj.injOn]

theorem final_outer :
    (∑ V ∈ (L.localPlan P).final, P.outer V) ≤ 2 + Grid.excess x P.P := by
  refine (sum_le_sum_of_subset_of_nonneg (L.localPlan P).final_sub
    (fun U _ _ => P.outer_nn hx U)).trans ?_
  rw [P.all_outer,Grid.excess]
  split
  · rename_i he
    have hcut : cutEdges (univ : Finset (Fin n)) = ∅ := by
      ext e
      induction e using Sym2.inductionOn with
      | _ a b => simp [mem_cutEdges_pair]
    simp [he,cutSum,hcut]
  linarith

theorem take_nn (r : HeadTripod.Rows C) : 0 ≤ κ r :=
  row_nn hn C L hc hK root P r (fun i => shares_nn C L hc hK root _ _ _)

theorem share_nn (r : HeadTripod.Rows C) (V : Finset (Fin n)) : 0 ≤ J r V :=
  row_nn hn C L hc hK root P r (fun i => shares_nn C L hc hK root _ _ _)

theorem share_col (v : Fin P.children.card) :
    (∑ r, J r (P.kid v)/F) ≤ P.outer (P.kid v) := by
  rw [← sum_div,rowShare_sum]
  rcases (HeadPole.F_nn (HeadPole.parent_excess_nn P hx)).eq_or_lt with h|h
  · rw [← h,div_zero]
    exact P.outer_nn hx _
  exact (div_le_iff₀ h).mpr (incoming_le hn C L hc hK W root P (P.kid_mem v))

def lossCell : HeadTripod.Cell (HeadTripod.Rows C) (Fin P.children.card) where
  live := univ
  rem := 𝕍
  e := Grid.excess x P.P
  b v := P.outer (P.kid v)
  share r v := J r (P.kid v)/F
  mass r := ∑ v ∈ 𝕍, J r (P.kid v)/F
  kept r := κ r / F
  nonneg r _ v _ := div_nonneg (share_nn hn C L hc hK root P r _)
    (HeadPole.F_nn (HeadPole.parent_excess_nn P hx))
  row _ _ := le_rfl
  col v _ := share_col hn C L hc hK root P v
  cut := (rem_sum L P P.outer).trans_le (final_outer L P)
  keep_nn r _ := div_nonneg (take_nn hn C L hc hK root P r)
    (HeadPole.F_nn (HeadPole.parent_excess_nn P hx))
  keep r _ v hv := div_le_div_of_nonneg_right
    (rowShare_le hn C L hc hK root P r (rem_child L P hv))
    (HeadPole.F_nn (HeadPole.parent_excess_nn P hx))

local notation "𝕄" => lossCell hn C L hc hK (T := T) root P

theorem loss_eq :
    secondCost hn C L hc hK (T := T) W root P = F * (𝕄).loss := by
  have he : (𝕄).loss = ((∑ V ∈ (L.localPlan P).final, I V) - K) / F := by
    change (∑ r, ((∑ v ∈ 𝕍, J r (P.kid v) / F) - κ r / F)) = _
    rw [sum_sub_distrib,sum_comm,← sum_div,rowTake_sum]
    simp_rw [← sum_div,rowShare_sum]
    rw [rem_sum L P I,sub_div]
  rw [he,secondCost]
  by_cases hf : F = 0
  · rw [hf,zero_mul,sub_eq_zero]
    refine le_antisymm ?_ (kept_le hn C L hc hK root P)
    have hz : K ≥ 0 := by
      rw [← rowTake_sum]
      exact sum_nonneg fun r _ => take_nn hn C L hc hK root P r
    refine le_trans (sum_nonpos fun V hv => ?_) hz
    exact (incoming_le hn C L hc hK W root P ((L.localPlan P).final_sub hv)).trans_eq
      (by rw [hf,mul_zero])
  exact (mul_div_cancel₀ _ hf).symm

end Reservations.Laminar.HeadT1
#print axioms Reservations.Laminar.HeadT1.loss_eq
