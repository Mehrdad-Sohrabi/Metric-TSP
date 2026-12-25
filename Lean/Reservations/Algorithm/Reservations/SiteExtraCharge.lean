import Reservations.SiteExtraAccess
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! # Endpoint charges and the transfer on a cleared mate edge -/
noncomputable section
namespace Reservations.Assembly.SiteRequests.Selection
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests Laminar.HeadSite.Access HeadPole
set_option maxHeartbeats 3100000
set_option maxRecDepth 6200
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {C : ChildTrees d} {Z : SiteRequests L}
  (H : Z.Selection) (far inc : Fin L.m → Piece (n+1) → ℝ)
  (en : Fin L.m → Piece (n+1) → Prop) (pair r : Fin L.m → Piece (n+1) → ℝ)
  (ha : H.LowAdditional C far inc en pair) (hr : rateAllowed (L:=L) r)
local notation "𝕣" => Fin.last n
local notation "𝕘" => extraEnabled L en
local notation "𝕡" => (fun i U => inc i U + pair i U)
local notation "𝕞" => Z.extraAt pair inc

def settle (i : Fin L.m) (U : Piece (n+1)) :=
  if 𝕣 ∈ U then (pair i (L.U i) + pair i (L.V i)) - pair i U
  else if pairCleared L i then -pair i U else 0

include ha in
theorem settle_sum (i : Fin L.m) :
    0 ≤ settle (L:=L) pair i (L.U i) + settle (L:=L) pair i (L.V i) := by
  have hu := (ha i (U:=L.U i) (mem_insert_self _ _)).2.2.2.2.1
  have hv := (ha i (U:=L.V i) (mem_insert_of_mem (mem_singleton_self _))).2.2.2.2.1
  unfold settle pairCleared
  by_cases h : 𝕣 ∈ L.U i <;> by_cases h' : 𝕣 ∈ L.V i <;>
    simp only [h,h',true_or,or_true,false_or,ite_true,ite_false] <;> linarith only [hu,hv]

include ha in
theorem extra_nonroot (i : Fin L.m) {U : Piece (n+1)} (hu : U ∈ (L.step i).ends)
    (hroot : 𝕣 ∉ U) :
    retainedNet C L 𝕞 𝕘 (H.stopAt far) U ≤
    H.enabledAdd far en 𝕡 i U - (gamma:ℝ)*(H.outgoing i U + far i U + 𝕞 U/2) := by
  obtain ⟨_,_,_,ho,hp,_⟩ := ha i hu
  have hm : U ∈ L.removals := mem_biUnion.mpr ⟨i,mem_univ _,hu⟩
  have hpay : 𝕞 U ≤ Z.incoming i U + (inc i U + pair i U) := by
    rw [extraAt_eq pair Z inc i hu,extraIncoming,ite_eq_right hroot,← add_assoc]
    exact add_le_add le_rfl (by split; exacts [hp,le_rfl])
  have hc : 0 ≤ (chi:ℝ) := by norm_num [chi,mu,rho]
  have hs := mul_le_mul_of_nonneg_left (surcharge_mono (Grid.excess x U) hpay) hc
  rw [retainedNet,ite_eq_right hroot,uncharged,unspent,muted,
    H.stop_eq i hu,extra_enabled en i hu,enabledAdd,ite_eq_right hroot,
    HeadSite.outbound_at C L (L.removal_parent i hu)]
  simp only [hm,hroot,not_false_eq_true,true_and]
  by_cases hz : H.outgoing i U + far i U = 0 ∧ ¬en i U
  · simp only [hz,not_false_eq_true,true_and,ite_true]
    linarith only [hs,congrArg (fun a => (gamma:ℝ)*a) hz.1]
  simp only [hz,ite_false]
  linarith only [hs,mul_le_mul_of_nonneg_left ho gamma_nn]

include ha hr in
theorem extra_endpoint (i : Fin L.m) {U : Piece (n+1)} (hu : U ∈ (L.step i).ends) :
    retainedNet C L 𝕞 𝕘 (H.stopAt far) U - claim x 𝕞 (rateMap (L:=L) r) U ≤
    H.enabledAdd far en 𝕡 i U - (gamma:ℝ)*(H.outgoing i U + far i U +
      (Z.incoming i U + inc i U + pair i U)/2 + settle (L:=L) pair i U) -
      lowBonus r Z inc pair i U := by
  obtain ⟨hn,_,_,_,hp,_,_,hq⟩ := ha i hu
  rw [claim,rateMap_eq r i hu,lowBonus]
  by_cases hroot : 𝕣 ∈ U
  · have he : 0 ≤ Grid.excess x U := by
      rw [child_excess_eq (L.site i) (L.removal_parent i hu)]
      exact (L.site i).child_excess hx (L.removal_parent i hu)
    have hh := gain_half he (add_nonneg (add_nonneg (Z.incoming_bounds i U).1 hn) hp) (hr i hu).2
    have h₀ := gain_nn (Grid.excess x U) (𝕞 U) (hr i hu).1
    have h₁ := mul_le_mul_of_nonneg_left hq HeadPole.gamma_nn
    rw [retainedNet,ite_eq_left hroot,enabledAdd,ite_eq_left hroot,settle,ite_eq_left hroot]
    have h0 : 𝕞 U = 0 := by rw [extraAt_eq pair Z inc i hu,extraIncoming,ite_eq_left hroot]
    rw [h0] at h₀ ⊢
    simp only [HeadSite.surcharge,lt_self_iff_false,ite_false,mul_zero,add_zero]
    linarith only [h₀,h₁,hh]
  have h := H.extra_nonroot far inc en pair ha i hu hroot
  have he := Z.extraAt_eq pair inc i hu
  rw [extraIncoming,ite_eq_right hroot] at he
  rw [settle,ite_eq_right hroot]
  by_cases hs : pairCleared L i
  · rw [ite_eq_left hs,add_zero] at he
    rw [ite_eq_left hs,he]
    rw [he] at h
    have h' := gain_step (e:=Grid.excess x U) (m:=Z.incoming i U + inc i U) hp (hr i hu)
    linarith only [h,h']
  rw [ite_eq_right hs] at he
  rw [ite_eq_right hs,he]
  rw [he] at h
  linarith only [h]

include ha hr in
theorem extra_sites (hc : IsMetric c) (bonus : Fin L.m → ℝ)
    (hb : ∀ i, bonus i ≤ lowBonus r Z inc pair i (L.U i) + lowBonus r Z inc pair i (L.V i)) :
    (∑ U ∈ members c ∩ L.removals, arrival hc d.u U *
      (retainedNet C L 𝕞 𝕘 (H.stopAt far) U - claim x 𝕞 (rateMap (L:=L) r) U)) ≤
      atSites L (fun i => H.enabledNet far en 𝕡 i - bonus i) := by
  rw [L.sum_removed hc]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (d.positive (L.site i).level).le
  have h₁ := H.extra_endpoint far inc en pair r ha hr i (U := L.U i) (mem_insert_self _ _)
  have h₂ := H.extra_endpoint far inc en pair r ha hr i (U := L.V i) (mem_insert_of_mem (mem_singleton_self _))
  dsimp only
  rw [enabledNet,H.ordinary_funded i]
  linarith only [h₁,h₂,hb i,mul_le_mul_of_nonneg_left (H.settle_sum far inc en pair ha i) gamma_nn]

end Reservations.Assembly.SiteRequests.Selection
#print axioms Reservations.Assembly.SiteRequests.Selection.extra_sites
