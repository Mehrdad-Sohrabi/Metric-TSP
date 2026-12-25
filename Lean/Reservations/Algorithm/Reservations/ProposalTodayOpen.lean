import Reservations.ProposalTodayBound
import Reservations.ProposalTodayHighSupport
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Residual cells after all automatically selected head proposals

Any remaining positive charge is either a concrete low retention
case, an unlisted middle parent, or a high parent whose exterior
candidates carry nearly all the cut mass. All such parents are
root-free. The high count bound involves local candidates only.
-/
noncomputable section
namespace Reservations.Review.Initial.Access
open TSPGap RecursiveTSP RecursiveTSP.Pricing Assembly Finset Classical
  Column Grid Bands.Schedules Laminar Reservations.Directed HeadPole
open Laminar.HeadSite.Access Laminar.HeadSite Reservations.Exterior.Proposals
open Reservations.Exterior.Exchange Reservations.Exterior.Trees
set_option maxHeartbeats 4200000
set_option maxRecDepth 8300
variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
variable {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
  (C : ChildTrees (ProjectionBound.band c x s hs))
  {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀)
local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx
local notation "𝕟" => Nat.succ_pos n
local notation "𝕣" => Fin.last n
variable (en : Piece (n+1) → Prop) (m a : Piece (n+1) → ℝ)
local notation "𝕀" => enlarged C 𝕃 en m
local notation "𝕓" => mixedRate C 𝕃 en m a
local notation "𝔹" => selectedList hc hx C ht en (𝕀) (𝕓)
local notation "𝕁" => residual hc hx C ht en (𝕀) (𝕓) (𝔹)
variable (P : (ProjectionBound.band c x s hs).Region)
local notation "E" => Grid.excess x P.P
local notation "ℓ" => lossAt hc hx C ht en (𝕀) (𝕓) P


def upperHard : Prop :=
  E < 2 ∧ 4 ≤ ((𝕃).localPlan P).candidates.card ∧
  2+E < (((𝕃).localPlan P).candidates.card:ℝ) * Child.localRebate E ∧
  outsideCandidates 𝕃 P < Child.localRebate E ∧
  ∀ U ∈ ((𝕃).localPlan P).final, outsideCandidates 𝕃 P + P.outer U < Child.localRebate E

theorem upper_hard (hr : 𝕣 ∉ P.P) (hl : 0.4 ≤ E)
    (h : 0 < parentGap 𝕟 C 𝕃 hc ht (T:=K₀) P) :
    upperHard hx P := by
  have h0 := high_count 𝕟 C 𝕃 hc ht P hr hl h
  obtain ⟨h1,h2⟩ := high_support 𝕟 C 𝕃 hc ht P hr hl h
  have h3 := high_forces 𝕟 C 𝕃 hc ht P hr hl h
  refine ⟨h3.1,?_,h0,h1,h2⟩
  by_contra! hn
  have hh : (((𝕃).localPlan P).candidates.card:ℝ) ≤ 3 := by
    exact_mod_cast (show ((𝕃).localPlan P).candidates.card ≤ 3 by omega)
  have hp := (outsideCandidates_nn 𝕃 P).trans h1.le
  linarith only [hl,h0,mul_le_mul_of_nonneg_right hh hp,rebate_cap E]

def unlistedCase : Prop :=
  (E ≤ (y:ℝ) ∧ (Overloaded hc hx C ht en P ∨ PairWall hc hx C ht en P)) ∨
  ((y:ℝ) < E ∧ P.P ∉ (𝕃).removals ∧ (E < 0.4 ∨ upperHard hx P))

theorem unlisted_cases (ok : Laminar.HeadSite.Access.FinalCredit C 𝕃 m en)
    (ha : ∀ U ∈ (𝕃).removals, a U ∈ Set.Icc (0:ℝ) 1)
    (h : 0 < openBill hc hx C ht en m a P) :
    𝕣 ∉ P.P ∧ unlistedCase hc hx C ht en P := by
  rw [openBill] at h
  split at h
  · exact (lt_irrefl _ h).elim
  next off =>
    have ha' : ∀ U ∈ (𝕃).removals, 0 ≤ 𝕓 U :=
      fun U hU => (mixed_ok C 𝕃 en m a ok ha U hU).1
    have hr : 𝕣 ∉ P.P := by
      by_cases hm : P.P ∈ (𝕃).removals
      · have hI := (removed_positive hc hx C ht en (𝕀) (𝕓) P h hm).2.2
        exact fun hr => hI.ne' ((enlarged_ok C 𝕃 en m ok P.P hm).2.2.2 hr)
      exact (free_positive hc hx C ht en (𝕀) (𝕓) P h hm).1
    refine ⟨hr,?_⟩
    rcases le_or_gt E (y:ℝ) with he|he
    · exact .inl ⟨he,forced_retention hc hx C ht en (𝕀) (𝕓) P ha' h hr he off⟩
    have hn : P.P ∉ (𝕃).removals := fun hm => he.not_ge
      ((removed_positive hc hx C ht en (𝕀) (𝕓) P h hm).1.trans (by norm_num [y]))
    refine .inr ⟨he,hn,?_⟩
    rcases lt_or_ge E 0.4 with hl|hl
    · exact .inl hl
    exact .inr (upper_hard hc hx C ht P hr hl
      (free_positive hc hx C ht en (𝕀) (𝕓) P h hn).2)

end Reservations.Review.Initial.Access
#print axioms Reservations.Review.Initial.Access.unlisted_cases
