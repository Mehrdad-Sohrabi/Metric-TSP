import Reservations.SiteNeedyPrice
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Scalar bounds on the open primary rows with two selected members
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests SiteRequests.Selection Bands.Region.Schedule Discount
set_option maxHeartbeats 1250000
set_option maxRecDepth 3700
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) (rx : RationalData x) (i : Fin L.m)

theorem nonneg_needy : 0 ≤ (Sites.g₀:ℝ) := by exact_mod_cast (by decide +kernel : 0 ≤ Sites.g₀)

theorem activation_target :
    needyTarget L i ≤ 1-(fH:ℝ) := by
  have h := Grid.sc_le (by decide +kernel : 17/100+fH ≤ Column.theta+f)
  push_cast at h
  rw [needyTarget]
  linarith only [h,(L.valid i).2.2.2]

theorem keep_volume (hi : selectedOpen L i) (hk : keepMate L i)
    {U : Piece (n+1)} (hu : U ∈ (L.step i).ends) :
    (supplement L rx).mate i U = mateMass L i := by
  have hh : mateEligible L i rx U :=
    ⟨hi.1,hk,hu,.inl ((excess_le_large L hu).trans hi.2)⟩
  exact ite_eq_left hh

def pairShort (L : D.Schedules hx) (i : Fin L.m) :=
  max 0 (shortLoss L i - (theta:ℝ) + 0.17)

theorem kept_demand (hi : selectedOpen L i) (hk : keepMate L i)
    {U : Piece (n+1)} (hu : U ∈ (L.step i).ends) :
    openDemand L rx i U + 1.5*(gamma:ℝ)*freeOutput L i U ≤
      (Sites.g₀:ℝ) + 0.05775 + (gamma:ℝ)*shortLoss L i/2 +
        (gamma:ℝ)*pairShort L i/2 := by
  have hm : 1-(L.trial i).z-shortLoss L i ≤ mateMass L i := le_max_right ..
  have h₁ := mul_le_mul_of_nonneg_left hm gamma_nn
  have h₂ : max 0 (needyTarget L i - (freeOutput L i U + mateMass L i)) ≤ pairShort L i := by
    apply max_le_max le_rfl
    rw [needyTarget]
    linarith only [hm,(freeOutput_bounds L i U).1]
  have hs : 0 ≤ pairShort L i := le_max_left ..
  have hv := mul_nonneg gamma_nn hs
  have h0 := mul_nonneg gamma_nn (shortLoss_nn L i)
  have hn := mul_nonneg gamma_nn (mateMass_bounds L i).1
  rw [openDemand,keep_volume L rx i hi hk hu]
  split <;> linarith only [h₁,mul_le_mul_of_nonneg_left h₂ gamma_nn,hv,h0,hn,nonneg_needy]

theorem kept_assigned (hi : selectedOpen L i) (hk : keepMate L i)
    {U : Piece (n+1)} (hu : U ∈ (L.step i).ends) (hn : ¬unassigned L i U) :
    openDemand L rx i U ≤ 0.04575 - (gamma:ℝ)*(1-(L.trial i).z-shortLoss L i)/2 := by
  rw [openDemand,ite_eq_right hn,keep_volume L rx i hi hk hu]
  linarith only [mul_le_mul_of_nonneg_left
    (show 1-(L.trial i).z-shortLoss L i ≤ mateMass L i from le_max_right ..) gamma_nn,
    mul_nonneg gamma_nn (freeOutput_bounds L i U).1]

theorem output_present {U : Piece (n+1)} (hu : U ∈ (L.step i).ends)
    (hk : ¬keepMate L i) (hn : unassigned L i U) :
    eligibleEnd L i U ∧ offersFinal L i U ∧ freeOutput L i U = 1-(fH:ℝ)-missingAt L i U := by
  have hpos := (freeOutput_bounds L i U).1.lt_of_ne (fun h => hk ⟨U,hu,hn,h.symm⟩)
  obtain ⟨ha,hb⟩ := freeOutput_contact L i hpos
  exact ⟨ha,hb,ite_eq_left ⟨ha,hb⟩⟩

theorem full_demand {U : Piece (n+1)} (hu : U ∈ (L.step i).ends)
    (hk : ¬keepMate L i) (hn : unassigned L i U) :
    openDemand L rx i U ≤
      (gamma:ℝ)*(1-(f:ℝ))/2 - (Sites.g₀:ℝ) + 0.05775 + 2*(gamma:ℝ)*missingAt L i U := by
  have hb := (output_present L i hu hk hn).2.2
  have hm := (supplement_bound L rx i U).1
  have h₁ : max 0 (needyTarget L i-(freeOutput L i U+(supplement L rx).mate i U)) ≤
      missingAt L i U :=
    max_le (missingAt_nn L i U) (by linarith only [activation_target L i,hm,hb])
  have h₂ : (Sites.g₀:ℝ) = 3*(gamma:ℝ)*(1-(fH:ℝ))/4 := by
    rw [Sites.g₀,Sites.G]
    push_cast
    rw [show Sites.γ = gamma from rfl, show Sites.fH = fH from rfl]
    ring
  rw [openDemand,ite_eq_left hn]
  linarith only [h₂,mul_le_mul_of_nonneg_left h₁ gamma_nn,
    mul_le_mul_of_nonneg_left (L.valid i).2.2.2 gamma_nn,mul_nonneg gamma_nn hm,
    congrArg (fun z => (gamma:ℝ)*z) hb]

theorem assigned_demand {U : Piece (n+1)} (hn : ¬unassigned L i U) :
    openDemand L rx i U ≤ 0.04575 := by
  rw [openDemand,ite_eq_right hn]
  linarith only [mul_nonneg gamma_nn (freeOutput_bounds L i U).1,
    mul_nonneg gamma_nn (supplement_bound L rx i U).1]

theorem both_kept_cost (hi : selectedOpen L i) (hk : keepMate L i) :
    openDemand L rx i (L.U i) + openDemand L rx i (L.V i) +
      1.5*(gamma:ℝ)*(freeOutput L i (L.U i) + freeOutput L i (L.V i)) ≤
        2*(Sites.g₀:ℝ) + 0.1155 + (gamma:ℝ)*shortLoss L i + (gamma:ℝ)*pairShort L i := by
  have hu : L.U i ∈ (L.step i).ends := mem_insert_self ..
  have hv : L.V i ∈ (L.step i).ends := mem_insert_of_mem (mem_singleton_self _)
  linarith only [kept_demand L rx i hi hk hu,kept_demand L rx i hi hk hv]
end Reservations.Assembly
