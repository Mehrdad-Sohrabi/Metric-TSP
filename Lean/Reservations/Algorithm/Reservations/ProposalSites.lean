import Reservations.ProposalLesser
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! # The exact residual for a two-pole cell with no split above capacity -/
noncomputable section
namespace Reservations.Laminar.HeadTripod.Cell
open Finset
open scoped Classical
set_option maxHeartbeats 2000000
variable {I V : Type*} [Fintype V] (D : Cell I V) {G : SimpleGraph V}

theorem positive_remainder (hc : G.Preconnected) (hd : D.NoSplit G)
    {j : V → ℝ} (hj : ∀ v ∈ D.rem, 0 ≤ j v)
    (he : 0 ≤ D.e) (hu : D.e ≤ 0.24)
    (h : D.extraDebit j + 1.5*D.e < D.loss) :
    ∃ v w, v ≠ w ∧ D.large = {v,w} ∧ D.lesser v w ≤ (1+D.e)/2 ∧
      D.loss - D.extraDebit j ≤ D.lesser v w - D.target j v w := by
  have hd' := D.fee_le_extra j hj
  have hl : D.large.card = 2 := by
    by_cases hs : D.large.card ≤ 1
    · linarith only [D.small hs,hd',he,h]
    by_cases hm : 3 ≤ D.large.card
    · linarith only [D.three hc hd hm,hd',h]
    omega
  obtain ⟨v,w,hvw,hL⟩ := card_eq_two.mp hl
  have hv := D.large_sub (show v ∈ D.large by simp [hL])
  have hw := D.large_sub (show w ∈ D.large by simp [hL])
  have hR : relief D.e = 0 := by
    unfold relief
    rw [ite_eq_right (fun a => by linarith only [a.1,hu])]
  have hel := D.eligible_of_gap hc hd he hvw hL j hj (by linarith only [h,hR])
  refine ⟨v,w,hvw,hL,D.lesser_le_excess hc hd hvw hv hw,?_⟩
  have ht := hel.1
  have h₁ : 0 ≤ D.topDef v + j v := add_nonneg (le_max_left _ _) (hj _ hv)
  have h₂ : 0 ≤ D.topDef w + j w := add_nonneg (le_max_left _ _) (hj _ hw)
  unfold target at ht ⊢
  rw [D.two_extra hvw hL j hj,min_eq_right (by linarith only [ht,h₂]),
    min_eq_right (by linarith only [ht,h₁])]
  linarith only [D.away_poles hvw hv hw]

end Reservations.Laminar.HeadTripod.Cell

namespace Reservations.Laminar.HeadSite.Access
open Finset TSPGap RecursiveTSP Bands Grid HeadTripod HeadT1 HeadPole Column Exterior.Proposals
open scoped Classical
set_option maxHeartbeats 3100000
set_option maxRecDepth 6000
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {T : Finset (Label (n+1))}
variable (hn : 0 < n+1) (C : ChildTrees d) {hx : x ∈ subtourLP (n+1)} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label (n+1))} (hK : IsKruskal (-c) K₀)
  (en : Piece (n+1) → Prop) (m a : Piece (n+1) → ℝ) (P : d.Region)
local notation "𝕣" => Fin.last n
local notation "𝕄" => site_lossCell hn C L hc hK (T:=T) 𝕣 P
local notation "ℛ" => restricted hn C L hc hK (T:=T) 𝕣 en P
local notation "E" => Grid.excess x P.P
local notation "F" => Child.distribution E
local notation "δ" => freeDebt hn C L hc hK (T:=T) P + activeDebt hn C L hc hK (T:=T) m en a P

def actual :=
  if P.P ∈ L.removals then ℛ else 𝕄

local notation "D" => actual hn C L hc hK (T:=T) en P
def charge (removed : Prop) (e a t : ℝ) :=
  if removed then a * (Child.distribution e * t) else
    Child.distribution e * (t + 1.5*e) - parentRate e

theorem actual_excess : (D).e = E := by
  unfold actual
  split <;> rfl

theorem actual_target (hr : 𝕣 ∉ P.P) (v w : Fin P.children.card) :
    (D).target (poleFee P) v w = Small.reserve x P.P (P.kid v) (P.kid w) +
      Small.fees x P.P (P.kid v) (P.kid w) := by
  have hp : P.P ≠ univ := fun h => hr (h ▸ mem_univ _)
  have hu (v : Fin P.children.card) : P.kid v ≠ univ :=
    fun h => hr ((P.mem_children.mp (P.kid_mem v)).2 (h ▸ mem_univ _))
  have eq (v : Fin P.children.card) : poleFee P v =
      HeadPole.extra (ex x P.P) (ex x (P.kid v)) (outside x P.P (P.kid v)) := by
    rw [poleFee,Grid.excess,Grid.excess,ite_eq_right hp,ite_eq_right (hu v)]
    rfl
  rw [Cell.target,eq,eq]
  unfold actual
  split <;> rfl

theorem actual_width (hr : 𝕣 ∉ P.P) (v w : Fin P.children.card) :
    width hn C L hc hK (T:=T) 𝕣 P (D).live v w = (D).lesser v w - E/2 := by
  have hp : P.P ≠ univ := fun h => hr (h ▸ mem_univ _)
  rw [width,Grid.excess,ite_eq_right hp]
  unfold actual
  split <;> rfl

theorem outstanding (hr : 𝕣 ∉ P.P) (he : E ≤ 0.24)
    (ha : ∀ U ∈ L.removals, 0 ≤ a U) (h : 0 < δ) :
    (D).extraDebit (poleFee P) + 1.5*E < (D).loss ∧
      ∀ z, (D).loss - (D).extraDebit (poleFee P) ≤ z + 1.5*E →
        δ ≤ headCoeff * charge (P.P ∈ L.removals) E (a P.P) z := by
  by_cases hm : P.P ∈ L.removals
  · have hg : 0 < claim x m a P.P := by
      by_contra hh
      simp only [freeDebt,hm,or_true,ite_true,activeDebt,hh,and_false,ite_false,add_zero] at h
      exact lt_irrefl _ h
    rw [freeDebt,ite_eq_left (Or.inr hm),zero_add,activeDebt,ite_eq_left ⟨hm,hg⟩,
      extraScore] at h ⊢
    rw [actual,ite_eq_left hm]
    have hl : 0 < (ℛ).loss - (ℛ).extraDebit (poleFee P) - 1.5*E := by
      by_contra! hh
      rw [max_eq_left hh,mul_zero,mul_zero,mul_zero] at h
      exact lt_irrefl _ h
    refine ⟨by linarith only [hl],?_⟩
    intro z hz
    rw [charge,ite_eq_left hm,max_eq_right hl.le,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (by linarith only [hz])
        (F_nn (parent_excess_nn P hx))) (ha _ hm)) head_nn
  have hh : lowParent L P := ⟨hr,hm,he.trans (by norm_num [y])⟩
  rw [freeDebt,ite_eq_right (not_or_intro hr hm),activeDebt,
    ite_eq_right (fun h => hm h.1),add_zero] at h ⊢
  rw [actual,ite_eq_right hm]
  have h' := gap_low_forces hn C L hc hK (T:=T) P hh h
  have lo := (𝕄).gap_positive (parent_excess_nn P hx) hh.2.2 h'
  refine ⟨by rw [show (1.5:ℝ) = 3/2 by norm_num]; exact lo,?_⟩
  intro z hz
  refine (gap_low hn C L hc hK (T:=T) P hh).trans ?_
  rw [charge,ite_eq_right hm,Cell.lowNeed,max_eq_right ((lt_max_iff.mp h').resolve_left
    (lt_irrefl _)).le]
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub (mul_le_mul_of_nonneg_left hz (F_nn (parent_excess_nn P hx))) le_rfl) head_nn

end Reservations.Laminar.HeadSite.Access
#print axioms Reservations.Laminar.HeadSite.Access.outstanding
