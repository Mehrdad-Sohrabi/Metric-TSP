import Reservations.ProposalTodayMiddleTwo
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# An unpaid middle cell in the actual tariff comparison

The only pole counts left are two and three. When the split bound
holds, the two-pole case has strictly less than 0.30 deficiency.
-/
noncomputable section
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
local notation "δ" => parentGap hn C L hc hK (T:=T) P

theorem middle_targets :
    (cStar:ℝ)*L.mixedTargets P ≤ headCoeff * (𝕄).targetCost := by
  have sub : (L.localPlan P).candidates ⊆ (L.localPlan P).final := filter_subset _ _
  have hs := sum_le_sum_of_subset_of_nonneg
    (f:=fun U => Cell.targetPrice (P.outer U)) sub (fun U _ _ => Cell.targetPrice_nn (P.outer_nn hx U))
  have eq : (𝕄).targetCost =
      ∑ U ∈ (L.localPlan P).final, Cell.targetPrice (P.outer U) :=
    rem_sum L P (fun U => Cell.targetPrice (P.outer U))
  rw [eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs head_nn)
  rw [Bands.Schedules.mixedTargets,mul_sum,mul_sum]
  exact sum_le_sum fun U _ => Cell.surcharge_price (P.outer_nn hx U)

theorem middle_gap (hr : 𝕣 ∉ P.P) (hs : P.P ∉ L.removals)
    (hl : (y:ℝ) < E) (hu : E < 0.4) (hp : 0 < δ) :
    Cell.allowance (𝕄).e < (𝕄).loss-(𝕄).debit+(𝕄).targetCost := by
  have he : Child.distribution E = 1 := by
    rw [Child.distribution,min_eq_left]
    norm_num [y] at hl
    linarith only [hl]
  have h := (lt_max_iff.mp hp).resolve_left (lt_irrefl _)
  rw [siteDelta,site_loss_eq,he,one_mul,parent_middle hl hu] at h
  have h₁ := site_extra hn C L hc hK (T:=T) P
  rw [he,one_mul,one_mul] at h₁
  have h₂ := (𝕄).fee_le_extra (poleFee P) (fun v _ => poleFee_nn P hx v)
  have h₃ := middle_targets hn C L hc hK (T:=T) P
  have h₄ := best_middle L P hr hs hl hu
  change Cell.allowance E < _
  by_contra! h'
  rw [Cell.allowance] at h'
  linarith only [h,h₁,h₃,h₄,saves_nn L P,mul_le_mul_of_nonneg_left h₂ head_nn,
    mul_le_mul_of_nonneg_left h' head_nn]

theorem middle_pressure (hr : 𝕣 ∉ P.P) (hs : P.P ∉ L.removals)
    (hl : (y:ℝ) < E) (hu : E < 0.4) (hp : 0 < δ) :
    (𝕄).large.card = 3 ∨
      ∃ v w, v ≠ w ∧ (𝕄).large = {v,w} ∧
        ((𝕄).NoSplit G → (𝕄).topDef v + (𝕄).topDef w < 0.30) := by
  have h := middle_gap hn C L hc hK P hr hs hl hu hp
  have h₀ : ¬ (𝕄).large.card ≤ 1 := fun hk => h.not_ge ((𝕄).target_small hl hk)
  have h₁ : ¬ 4 ≤ (𝕄).large.card := fun hk => h.not_ge ((𝕄).target_four hu hk)
  by_cases h₃ : (𝕄).large.card = 3
  · exact .inl h₃
  have h₂ : (𝕄).large.card = 2 := by omega
  obtain ⟨v,w,hne,hvw⟩ := card_eq_two.mp h₂
  refine .inr ⟨v,w,hne,hvw,fun hsplit => ?_⟩
  by_contra! hT
  exact h.not_ge ((𝕄).middle_pair (child_connected C P) hsplit hne
    (by rw [hvw]; ext u; simp) hl hu hT)

end Reservations.Laminar.HeadSite
#print axioms Reservations.Laminar.HeadSite.middle_pressure
