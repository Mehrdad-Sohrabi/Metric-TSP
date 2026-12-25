import Reservations.ProposalNextNarrow
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! §8, middle interval. If three poles still owe a positive amount, then
the original-parent test succeeds. In particular we do not have to assume
that rule (i) applies to directions that have already been dropped. -/
noncomputable section
namespace Reservations.Laminar.HeadTripod.Cell
open Finset Column HeadPole
open scoped Classical
variable {I V : Type*} (D : Cell I V)

/-- Sum the three fixed-child bounds before paying the child deficits.
This works for arbitrary splits, including those with missing directions. -/
theorem three_middle_bound (hk : D.large.card = 3) (hu : D.e < 0.4) :
    D.loss - D.debit + D.targetCost ≤ allowance D.e + 0.7115 := by
  have h := sum_le_sum (s:=D.large) fun v hv => show D.loss ≤ 2 + D.e - D.b v from by
    have h := D.large_sub hv
    simpa only [sum_singleton] using
      (D.fixed h).trans (D.away_cut (singleton_subset_iff.mpr h))
  rw [sum_sub_distrib] at h
  simp only [sum_const,hk,nsmul_eq_mul,Nat.cast_ofNat] at h
  have defic : (∑ v ∈ D.large, (1 - D.b v)) ≤ D.debit :=
    (sum_le_sum fun v hv => show 1-D.b v ≤ D.fee v from by
      rw [D.fee_large hv]
      exact le_max_right _ _).trans (D.fee_subset D.large_sub)
  rw [sum_sub_distrib] at defic
  simp only [sum_const,hk,nsmul_eq_mul,Nat.cast_ofNat] at defic
  have debit := D.debit_large
  rw [hk] at debit
  norm_num at debit
  obtain ⟨v,u,w,hvu,hvw,huw,eq⟩ := card_eq_three.mp hk
  rw [allowance]
  linarith only [h,defic,debit,hu,(D.target_three_poles hvu hvw huw eq hu).1]

end Reservations.Laminar.HeadTripod.Cell

namespace Reservations.Laminar.HeadSite
open Finset TSPGap RecursiveTSP Bands Grid Column HeadPole HeadTripod HeadT1
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 7200
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {T : Finset (Label (n+1))}
variable (hn : 0 < n+1) (C : ChildTrees d) {hx : x ∈ subtourLP (n+1)} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label (n+1))} (hK : IsKruskal (-c) K₀)
  (P : d.Region)
local notation "𝕣" => Fin.last n
local notation "𝕄" => site_lossCell hn C L hc hK (T := T) 𝕣 P
local notation "E" => Grid.excess x P.P
local notation "G" => edgeGraph (C.tree P)
local notation "δ" => gross_parentGap hn C L hc hK (T:=T) P

local notation "𝕓" => incomingOuter d P.P
theorem middle_pressure_after_return (hr : 𝕣 ∉ P.P) (hs : P.P ∉ L.removals)
    (hl : (y:ℝ) < E) (hu : E < 0.4) (hp : stillOwes hn C L hc hK (T:=T) P) :
    Cell.allowance (𝕄).e + (if 𝕓 ≤ 1 then 𝕓 else 0.7115) <
      (𝕄).loss - (𝕄).debit + (𝕄).targetCost := by
  have he : Child.distribution E = 1 := by
    rw [Child.distribution,min_eq_left]
    norm_num [y] at hl
    linarith only [hl]
  have hb := incomingOuter_nn (d:=d) hx P.P
  have h₀ := owes_credit hn C L hc hK P hs hl (hu.le.trans (by norm_num)) hp
  have h := (lt_max_iff.mp h₀).resolve_left
    (not_lt.mpr (mul_nonneg head_nn (ite_nonneg hb (by norm_num))))
  rw [siteDelta,site_loss_eq,he,one_mul,parent_middle hl hu] at h
  have h₁ := site_extra hn C L hc hK (T:=T) P
  rw [he,one_mul,one_mul] at h₁
  have h₂ := (𝕄).fee_le_extra (poleFee P) (fun v _ => poleFee_nn P hx v)
  have h₃ := middle_targets hn C L hc hK (T:=T) P
  have h₄ := best_middle L P hr hs hl hu
  change Cell.allowance E + (if 𝕓 ≤ 1 then 𝕓 else 0.7115) < _
  by_contra! h'
  rw [Cell.allowance] at h'
  linarith only [h,h₁,h₃,h₄,mul_le_mul_of_nonneg_left h₂ head_nn,
    mul_le_mul_of_nonneg_left h' head_nn]

open Access

theorem middle_pair_or_wall (hr : 𝕣 ∉ P.P) (hs : P.P ∉ L.removals)
    (hl : (y:ℝ) < E) (hu : E < 0.4) (hp : stillOwes hn C L hc hK (T:=T) P) :
    (𝕄).large.card = 2 ∨
      ((𝕄).large.card = 3 ∧ 𝕓 ≤ 1 ∧ testedWall hn C L hc hK (T:=T) P) := by
  rcases middle_after_return hn C L hc hK P hr hs hl hu hp with h|⟨v,w,ne,hw,_⟩
  · have hb : 𝕓 ≤ 1 := by
      by_contra big
      have pressure := middle_pressure_after_return hn C L hc hK P hr hs hl hu hp
      rw [ite_eq_right big] at pressure
      exact pressure.not_ge ((𝕄).three_middle_bound h.1 hu)
    refine .inr ⟨h.1,hb,triple_wall hn C L hc hK P hr h.1 ?_⟩
    intro v u w a b c eq
    have force := h.2.2 v u w a b c (by rw [eq]; ext; simp)
    rwa [ite_eq_left hb] at force
  exact .inl (card_eq_two.mpr ⟨v,w,ne,by rw [hw]; ext; simp⟩)

end Reservations.Laminar.HeadSite
#print axioms Reservations.Laminar.HeadSite.middle_pair_or_wall
