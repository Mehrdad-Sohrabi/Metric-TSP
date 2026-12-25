import Reservations.ProposalNextMiddle
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Maximum support and unused exterior capacity

A high cell must have at least one genuinely diffuse live row. The number
of positive shares on that single row is bounded below by the same argument
that bounds the total number of candidate children.
-/
noncomputable section
namespace Reservations.Laminar.HeadTripod.Cell
open Finset Column HeadPole
open scoped Classical
set_option maxHeartbeats 2300000
set_option maxRecDepth 6900
variable {I V : Type*} (D : Cell I V)

def unused := ∑ v ∈ D.rem, (D.b v - ∑ i ∈ D.live, D.share i v)

def peak := D.unused + ∑ i ∈ D.live, D.kept i

def supportRow (i : I) := D.rem.filter (fun v => 0 < D.share i v)

theorem unused_nn : 0 ≤ D.unused :=
  sum_nonneg fun v hv => sub_nonneg.mpr (D.col v hv)

theorem peak_nn : 0 ≤ D.peak :=
  add_nonneg D.unused_nn (sum_nonneg fun i hi => D.keep_nn i hi)

theorem loss_peak : D.loss = (∑ v ∈ D.rem, D.b v) - D.peak := by
  rw [loss,peak,unused,sum_sub_distrib,sum_sub_distrib,sum_comm (s:=D.live) (t:=D.rem)]
  ring

theorem support_bound {i : I} (hi : i ∈ D.live) :
    (∑ v ∈ D.rem, D.share i v) ≤ ((D.supportRow i).card:ℝ) * D.kept i := by
  have eq : ∑ v ∈ D.rem, D.share i v = ∑ v ∈ D.supportRow i, D.share i v := by
    symm
    refine sum_subset (filter_subset _ _) ?_
    intro v hv hn
    exact le_antisymm (le_of_not_gt fun h => hn (mem_filter.mpr ⟨hv,h⟩)) (D.nonneg i hi v hv)
  rw [eq]
  refine le_trans (sum_le_sum (s := D.supportRow i) fun v hv =>
    D.keep i hi v (mem_filter.mp hv).1) ?_
  rw [sum_const,nsmul_eq_mul]

theorem cap_peak {k : ℝ} (hk : 1 ≤ k) (h : ∀ i ∈ D.live, ((D.supportRow i).card:ℝ) ≤ k) :
    (∑ v ∈ D.rem, D.b v) ≤ k * D.peak := by
  have hl := sum_le_sum (s:=D.live) fun i hi => (D.support_bound hi).trans
    (mul_le_mul_of_nonneg_right (h i hi) (D.keep_nn i hi))
  have h₀ := le_mul_of_one_le_left D.unused_nn hk
  rw [sum_comm,← mul_sum] at hl
  rw [peak,mul_add]
  refine le_trans ?_ (add_le_add h₀ hl)
  rw [unused,sum_sub_distrib,sub_add_cancel]

end Reservations.Laminar.HeadTripod.Cell
#print axioms Reservations.Laminar.HeadTripod.Cell.loss_peak
#print axioms Reservations.Laminar.HeadTripod.Cell.cap_peak

namespace Reservations.Laminar.HeadSite
open Finset TSPGap RecursiveTSP Bands Grid Column HeadPole HeadTripod HeadT1
open scoped Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 7000
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {T : Finset (Label (n+1))}
variable (hn : 0 < n+1) (C : ChildTrees d) {hx : x ∈ subtourLP (n+1)} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label (n+1))} (hK : IsKruskal (-c) K₀)
  (P : d.Region)
local notation "𝕣" => Fin.last n
local notation "𝕄" => site_lossCell hn C L hc hK (T := T) 𝕣 P
local notation "E" => Grid.excess x P.P
local notation "F" => Child.distribution (Grid.excess x P.P)
local notation "Δ" => siteDelta hn C L hc hK (T := T) P
local notation "𝒬" => L.localPlan P
local notation "B" => Child.localRebate (Grid.excess x P.P)
local notation "δ" => gross_parentGap hn C L hc hK (T:=T) P

local notation "𝕓" => incomingOuter d P.P


theorem peak_after_return (hr : 𝕣 ∉ P.P) (hs : P.P ∉ L.removals) (hl : 0.4 ≤ E)
    (hp : stillOwes hn C L hc hK (T:=T) P) :
    outsideCandidates L P + (𝕄).peak + 𝕓 < B := by
  obtain ⟨hu,hb,_,_⟩ := high_after_return hn C L hc hK P hr hs hl hp
  have h := owes_credit hn C L hc hK P hs
    ((by norm_num [y] : (y:ℝ) < 0.4).trans_le hl) hu.le hp
  rw [ite_eq_left (hb.le.trans ((rebate_cap E).trans (by norm_num)))] at h
  have h₀ := incomingOuter_nn (d:=d) hx P.P
  have eq : outsideCandidates L P = outsideFees L P := by
    rw [outsideCandidates,outsideFees]
    congr 1
    refine sum_congr rfl fun U hU => ?_
    have he := incoming_noncandidate hn C L hc hK P hr hl h₀ h hU
    exact (min_eq_left (le_max_of_le_right (by linarith only [he] :
      P.outer U ≤ 1-P.outer U))).symm
  rw [eq]
  exact incoming_deficit hn C L hc hK P hr hl h₀ h (𝕄).loss_peak.le

theorem diffuse_after_return (hr : 𝕣 ∉ P.P) (hs : P.P ∉ L.removals) (hl : 0.4 ≤ E)
    (hp : stillOwes hn C L hc hK (T:=T) P) :
    ∃ i ∈ (𝕄).live, 2+E < (((𝕄).supportRow i).card:ℝ)*(B - 𝕓) := by
  have hb := (high_after_return hn C L hc hK P hr hs hl hp).2.1
  have hf := peak_after_return hn C L hc hK P hr hs hl hp
  have h₀ := incomingOuter_nn (d:=d) hx P.P
  have h₁ : 1 ≤ (2+E)/(B-𝕓) := (le_div_iff₀ (sub_pos.mpr hb)).mpr (by
    linarith only [rebate_cap E,h₀,hl])
  have ho : (𝒬).outside ≤ outsideCandidates L P :=
    le_add_of_nonneg_right (sum_nonneg fun _ _ => P.outer_nn hx _)
  have hh : (𝒬).outside + (𝕄).peak < B-𝕓 := by linarith only [ho,hf]
  have hv := mul_lt_mul_of_pos_left hh (zero_lt_one.trans_le h₁)
  rw [mul_add,div_mul_cancel₀ _ (sub_pos.mpr hb).ne'] at hv
  by_contra! h
  have hk := (𝕄).cap_peak h₁ fun i hi => (le_div_iff₀ (sub_pos.mpr hb)).mpr (h i hi)
  rw [mass_after hn C L hc hK (T:=T) P hr] at hk
  linarith only [hk,hv,le_mul_of_one_le_left (outside_nn L P) h₁]

end Reservations.Laminar.HeadSite
#print axioms Reservations.Laminar.HeadSite.peak_after_return
#print axioms Reservations.Laminar.HeadSite.diffuse_after_return
