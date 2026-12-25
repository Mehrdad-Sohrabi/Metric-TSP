import Reservations.ProposalNextPairs
import Reservations.ProposalNextTriples
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Incoming mass and the middle-cell obstruction

The alternatives involve only the specified support weights, pole masses
and the split graph. A positive residual really forces one of these tests.
-/
noncomputable section
namespace Reservations.Laminar.HeadTripod.Cell
open Finset Column HeadPole
open scoped Classical
set_option maxHeartbeats 4100000
set_option maxRecDepth 6900
variable {I V : Type*} (D : Cell I V) {G : SimpleGraph V} {b : ℝ}

def MiddleObstruction (G : SimpleGraph V) (b : ℝ) : Prop :=
  (D.large.card = 3 ∧
    (D.NoSplit G → b < 0.221) ∧
    ∀ v u w, v ≠ u → v ≠ w → u ≠ w → D.large = {v,u,w} →
      (if b ≤ 1 then b else 0.7115) < D.hitMass (D.hitsBoth v u) ∧
      1 + D.e + (if b ≤ 1 then b else 0.7115) < D.hitMass (D.hitsTwo v u w)) ∨
  (∃ v w, v ≠ w ∧ D.large = {v,w} ∧
    ((¬D.NoSplit G ∧ 1 + D.e < D.hitMass (D.hitsBoth v w)) ∨
    (D.e + (D.topDef v + D.topDef w) + b < 0.577 ∧ D.targetCost ≤ 0.06179 ∧
      2*(allowance D.e + b + (D.topDef v + D.topDef w) - 0.06179) <
        D.hitMass (D.hitsBoth v w))))

theorem obstructed_middle (hc : G.Preconnected) (hb : 0 ≤ b)
    (hl : (y:ℝ) < D.e) (hu : D.e < 0.4)
    (hp : allowance D.e + (if b ≤ 1 then b else 0.7115) < D.loss-D.debit+D.targetCost) :
    D.MiddleObstruction G b := by
  have hr : 0 ≤ (if b ≤ 1 then b else 0.7115) := ite_nonneg hb (by norm_num)
  have h := lt_of_le_of_lt (le_add_of_nonneg_right hr) hp
  have h₀ : ¬ D.large.card ≤ 1 := fun hk => h.not_ge (D.target_small hl hk)
  have h₁ : ¬ 4 ≤ D.large.card := fun hk => h.not_ge (D.target_four hu hk)
  by_cases h₃ : D.large.card = 3
  · left
    refine ⟨h₃,?_,fun v u w hvu hvw huw hh => D.triple_pressure hvu hvw huw hh hu hl hr hp⟩
    intro hs
    have hm := D.triple_no_split hc hs h₃ hu hp
    split at hm
    · exact hm
    norm_num at hm
  have h₂ : D.large.card = 2 := by omega
  obtain ⟨v,w,hne,hvw⟩ := card_eq_two.mp h₂
  right
  refine ⟨v,w,hne,hvw,?_⟩
  have hv := D.large_sub (show v ∈ D.large by simp [hvw])
  have hw := D.large_sub (show w ∈ D.large by simp [hvw])
  by_cases h : D.lesser v w ≤ (1+D.e)/2
  · right
    have h' := D.pair_pressure hne hvw hu hl hr hp h
    split at h'
    · exact h'
    have he : 0.282 < D.e := (by norm_num [y] : (0.282:ℝ) < y).trans hl
    have ht (a) : 0 ≤ D.topDef a := le_max_left _ _
    linarith only [ht v,ht w,h'.1,he]
  exact .inl ⟨fun hs => h (D.lesser_le_excess hc hs hne hv hw),
    by linarith only [h,D.lesser_hit hne hv hw]⟩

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
theorem middle_after_return (hr : 𝕣 ∉ P.P) (hs : P.P ∉ L.removals)
    (hl : (y:ℝ) < E) (hu : E < 0.4) (hp : stillOwes hn C L hc hK (T:=T) P) :
    (𝕄).MiddleObstruction G 𝕓 := by
  have he : Child.distribution E = 1 := by
    rw [Child.distribution,min_eq_left]
    norm_num [y] at hl
    linarith only [hl]
  have hb := incomingOuter_nn (d:=d) hx P.P
  refine (𝕄).obstructed_middle (child_connected C P) hb hl hu ?_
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

end Reservations.Laminar.HeadSite
#print axioms Reservations.Laminar.HeadTripod.Cell.obstructed_middle
#print axioms Reservations.Laminar.HeadSite.middle_after_return
