import Reservations.ProposalNextReturn
import Reservations.ProposalTodayHighSupport
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # High cells after recovering the incoming allowance -/
noncomputable section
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

def stillOwes := (mu:ℝ) * childReturn L P.P < δ

theorem owes_pos (hp : stillOwes hn C L hc hK (T:=T) P) : 0 < δ :=
  lt_of_le_of_lt (mul_nonneg (by norm_num [mu,rho]) (childReturn_nn L P.P)) hp

theorem owes_credit (hs : P.P ∉ L.removals) (hl : (y:ℝ) < E) (hu : E ≤ 2)
    (hp : stillOwes hn C L hc hK (T:=T) P) :
    headCoeff * (if 𝕓 ≤ 1 then 𝕓 else 0.7115) < δ := by
  rw [← childReturn_high L hs hl hu]
  exact hp

include hn C hc hK T in
theorem gross_fee_budget :
    headCoeff * (F * (outsideFees L P - (𝒬).outside)) + savings L P ≤
      ∑ U ∈ (𝒬).final, localExtra P U := by
  have h := site_extra hn C L hc hK (T:=T) P
  have hb := (𝕄).fee_le_extra (poleFee P) (fun u _ => poleFee_nn P hx u)
  change (∑ v ∈ HeadTripod.remaining L P, candidateUnit (P.outer (P.kid v))) ≤ _ at hb
  rw [rem_sum L P (fun U => candidateUnit (P.outer U))] at hb
  have hs : (𝒬).candidates ⊆ (𝒬).final := filter_subset _ _
  rw [← sum_sdiff hs] at hb
  change _ + candidateD L P ≤ _ at hb
  have hh := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hb (F_nn (parent_excess_nn P hx))) head_nn
  rw [outsideFees]
  linarith only [h,hh]
variable {r : ℝ}
theorem incoming_deficit (hr : 𝕣 ∉ P.P) (hl : 0.4 ≤ E)
    (hr₀ : 0 ≤ r) (hp : headCoeff*r < δ) {b : ℝ} (hu : (𝕄).loss ≤ (∑ v ∈ (𝕄).rem, (𝕄).b v) - b) :
    outsideFees L P + b + r < B := by
  have hd : F = 1 := by rw [Child.distribution,min_eq_left (by linarith only [hl])]
  have hg := (lt_max_iff.mp hp).resolve_left (not_lt.mpr (mul_nonneg head_nn hr₀))
  rw [parent_high hl,siteDelta,site_loss_eq,hd,one_mul] at hg
  have fee := gross_fee_budget hn C L hc hK (T:=T) P
  rw [hd,one_mul] at fee
  rw [mass_after hn C L hc hK (T:=T) P hr] at hu
  by_contra! h
  have h' : (𝕄).loss ≤ (2+E-B)+(outsideFees L P - (𝒬).outside)+r := by linarith only [hu,h]
  linarith only [hg,mul_le_mul_of_nonneg_left h' head_nn,best_nonpos L P,fee]

theorem incoming_deficit_child (hr : 𝕣 ∉ P.P) (hl : 0.4 ≤ E)
    (hr₀ : 0 ≤ r) (hp : headCoeff*r < δ) {U} (hu : U ∈ (𝒬).final) :
    outsideFees L P + P.outer U + r < B := by
  have hv := (𝒬).final_sub hu
  obtain ⟨i,rfl⟩ := P.kid_onto hv
  have hi : i ∈ (𝕄).rem :=
    mem_filter.mpr ⟨mem_univ _,(L.final_iff_not_removed hv).mp hu⟩
  exact incoming_deficit hn C L hc hK P hr hl hr₀ hp ((𝕄).loss_minus hi)

theorem incoming_noncandidate (hr : 𝕣 ∉ P.P) (hl : 0.4 ≤ E)
    (hr₀ : 0 ≤ r) (hp : headCoeff*r < δ) {U} (hu : U ∈ (𝒬).final \ (𝒬).candidates) :
    P.outer U < 1/2 := by
  have h := incoming_deficit_child hn C L hc hK P hr hl hr₀ hp (mem_sdiff.mp hu).1
  have hh : candidateUnit (P.outer U) ≤ outsideFees L P := by
    rw [outsideFees]
    exact (single_le_sum (f:= fun U => candidateUnit (P.outer U))
      (fun V _ => le_min (P.outer_nn hx V) (le_max_left _ _)) hu).trans
        (le_add_of_nonneg_left (outside_nn L P))
  by_contra! hi
  have h1 : 1 - P.outer U ≤ candidateUnit (P.outer U) :=
    le_min (by linarith only [hi]) (le_max_right _ _)
  linarith only [h,hh,h1,rebate_cap E,hr₀]

theorem incoming_support (hr : 𝕣 ∉ P.P) (hl : 0.4 ≤ E) (hr₀ : 0 ≤ r) (hp : headCoeff*r < δ) :
    outsideCandidates L P + r < B ∧
    ∀ U ∈ (𝒬).final, outsideCandidates L P + P.outer U + r < B := by
  have eq : outsideCandidates L P = outsideFees L P := by
    rw [outsideCandidates,outsideFees]
    congr 1
    refine sum_congr rfl fun U hu => ?_
    have h := incoming_noncandidate hn C L hc hK P hr hl hr₀ hp hu
    exact (min_eq_left (le_max_of_le_right (by linarith only [h] :
      P.outer U ≤ 1-P.outer U))).symm
  rw [eq]
  have hh := incoming_deficit hn C L hc hK P hr hl hr₀ hp (b:=0) (by
    rw [sub_zero]; exact (𝕄).loss_cut)
  exact ⟨by simpa only [add_zero] using hh,fun _ hu =>
    incoming_deficit_child hn C L hc hK P hr hl hr₀ hp hu⟩

theorem high_after_return (hr : 𝕣 ∉ P.P) (hs : P.P ∉ L.removals) (hl : 0.4 ≤ E)
    (hp : stillOwes hn C L hc hK (T:=T) P) :
    E < 2 ∧ 𝕓 < B ∧ outsideCandidates L P + 𝕓 < B ∧
    ∀ U ∈ (𝒬).final, outsideCandidates L P + P.outer U + 𝕓 < B := by
  have h₀ := owes_pos hn C L hc hK P hp
  have hn₀ := outsideCandidates_nn L P
  have hu : E < 2 := by
    by_contra! he
    have h := (incoming_support hn C L hc hK (T:=T) P hr hl
      (le_refl 0) (by rw [mul_zero]; exact h₀)).1
    rw [Child.localRebate,ite_eq_right (by linarith only [he]),
      max_eq_left (by linarith only [he])] at h
    linarith only [h,hn₀]
  have h := owes_credit hn C L hc hK P hs
    ((by norm_num [y] : (y:ℝ) < 0.4).trans_le hl) hu.le hp
  split at h
  · have hh := incoming_support hn C L hc hK P hr hl (incomingOuter_nn hx _) h
    exact ⟨hu,by linarith only [hh.1,hn₀],hh⟩
  have hh := incoming_support hn C L hc hK P hr hl (by norm_num) h
  linarith only [hh.1,hn₀,rebate_cap E]

theorem count_after_return (hr : 𝕣 ∉ P.P) (hs : P.P ∉ L.removals) (hl : 0.4 ≤ E) (hp : stillOwes hn C L hc hK (T:=T) P) :
    2+E < ((𝒬).candidates.card:ℝ) * (B - 𝕓) := by
  obtain ⟨_,_,h₀,h₁⟩ := high_after_return hn C L hc hK P hr hs hl hp
  have hm := high_mass hn C L hc hK (T:=T) P hr
  have hs : (𝒬).candidates ⊆ (𝒬).final := filter_subset _ _
  have hne : (𝒬).candidates.Nonempty := by
    by_contra hn'
    rw [not_nonempty_iff_eq_empty.mp hn',sum_empty,add_zero] at hm
    linarith only [hm,hl,h₀,rebate_cap E,incomingOuter_nn (d:=d) hx P.P]
  have hh : (∑ U ∈ (𝒬).candidates, (outsideCandidates L P + P.outer U)) <
      ∑ _U ∈ (𝒬).candidates, (B - 𝕓) :=
    sum_lt_sum_of_nonempty hne (fun _ hu => lt_sub_iff_add_lt.mpr (h₁ _ (hs hu)))
  rw [sum_add_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at hh
  have h1 : (1:ℝ) ≤ (𝒬).candidates.card := by exact_mod_cast hne.card_pos
  linarith only [hh,hm,le_mul_of_one_le_left (outsideCandidates_nn L P) h1]

end Reservations.Laminar.HeadSite
#print axioms Reservations.Laminar.HeadSite.high_after_return
#print axioms Reservations.Laminar.HeadSite.count_after_return
