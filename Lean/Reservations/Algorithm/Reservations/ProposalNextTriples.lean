import Reservations.ProposalNextCrowded
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Necessary joint and alternative split masses for three middle poles -/
noncomputable section
namespace Reservations.Laminar.HeadTripod.Cell
open Finset Column HeadPole
open scoped Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 6900
variable {I V : Type*} (D : Cell I V) {G : SimpleGraph V}
  {v u w : V} {r : ℝ}

theorem target_three_poles (hvu : v ≠ u) (hvw : v ≠ w) (huw : u ≠ w)
    (hl : D.large = {v,u,w}) (he : D.e < 0.4) :
    D.targetCost ≤ 0.20572 ∧
    (0.53 < D.b w → D.targetCost ≤ 0.167*(D.e+D.topDef w) + 0.074*0.74) := by
  have hv : v ∈ D.large := by simp [hl]
  have hu : u ∈ D.large := by simp [hl]
  have hw : w ∈ D.large := by simp [hl]
  have bv := (mem_filter.mp hv).2
  have bu := (mem_filter.mp hu).2
  have bw := (mem_filter.mp hw).2
  have ht : ({v,u,w} : Finset V) ⊆ D.rem := hl ▸ D.large_sub
  have hs : D.rem \ {v,u,w} ⊆ D.rem := sdiff_subset
  have h := D.away_cut ht
  rw [targetCost,← sum_sdiff ht]
  simp only [sum_insert (show v ∉ ({u,w} : Finset V) by simp [hvu,hvw]),
    sum_insert (show u ∉ ({w} : Finset V) by simp [huw]),sum_singleton] at h ⊢
  constructor
  · have h₂ := D.target_two_caps hs (by linarith only [h,bv,bu,bw,he])
    linarith only [h₂,target_pole bv,target_pole bu,target_pole bw]
  intro hlarge
  rw [target_off hlarge,topDef]
  linarith only [D.target_sum hs,target_pole bv,target_pole bu,h,bv,bu,
    le_max_right (0:ℝ) (1-D.b w)]

theorem triple_pressure (hvu : v ≠ u) (hvw : v ≠ w) (huw : u ≠ w)
    (hl : D.large = {v,u,w}) (he : D.e < 0.4) (he' : (y:ℝ) < D.e) (hr : 0 ≤ r)
    (hp : allowance D.e + r < D.loss-D.debit+D.targetCost) :
    r < D.hitMass (D.hitsBoth v u) ∧
    1 + D.e + r < D.hitMass (D.hitsTwo v u w) := by
  have hv : v ∈ D.large := by simp [hl]
  have hu : u ∈ D.large := by simp [hl]
  have hw : w ∈ D.large := by simp [hl]
  have ht : ({v,u,w} : Finset V) ⊆ D.rem := hl ▸ D.large_sub
  have hcut := D.away_cut ht
  rw [sum_insert (show v ∉ ({u,w} : Finset V) by simp [hvu,hvw]),
    sum_insert (show u ∉ ({w} : Finset V) by simp [huw]),sum_singleton] at hcut
  have hn : 0 ≤ ∑ a ∈ D.rem \ {v,u,w}, D.b a :=
    sum_nonneg fun _ hi => D.b_nn (mem_sdiff.mp hi).1
  have bounds := D.three_hit_bounds hvu hvw huw
    (D.large_sub hv) (D.large_sub hu) (D.large_sub hw)
  have targets := D.target_three_poles hvu hvw huw hl he
  have h₀ : 0.282 < D.e := (by norm_num [y] : (0.282:ℝ) < y).trans he'
  have h₁ (a) : 1-D.b a ≤ D.topDef a := le_max_right _ _
  have h₂ (a) : 0 ≤ D.topDef a := le_max_left _ _
  rw [allowance,D.three_debit hvu hvw huw hl] at hp
  constructor
  · by_contra! hh
    by_cases h : 0.53 < D.b w
    · linarith only [h₀,he,bounds.1,hp,hh,hcut,hn,h₁ v,h₁ u,h₂ w,hr,targets.2 h]
    linarith only [h₀,he,bounds.1,hp,hh,hcut,hn,h₁ v,h₁ u,h₁ w,hr,targets.1,h]
  by_contra! hh
  linarith only [he,bounds.2,hp,hh,hcut,hn,h₁ v,h₁ u,h₁ w,hr,targets.1]

theorem triple_no_split (hc : G.Preconnected) (hs : D.NoSplit G) (hk : D.large.card = 3)
    (he : D.e < 0.4) (hp : allowance D.e + r < D.loss-D.debit+D.targetCost) :
    r < 0.221 := by
  obtain ⟨v,u,w,hvu,hvw,huw,hl⟩ := card_eq_three.mp hk
  have ht := (D.target_three_poles hvu hvw huw hl he).1
  rw [allowance] at hp
  linarith only [hp,ht,he,D.three hc hs hk.ge]

end Reservations.Laminar.HeadTripod.Cell
#print axioms Reservations.Laminar.HeadTripod.Cell.triple_pressure
#print axioms Reservations.Laminar.HeadTripod.Cell.triple_no_split
