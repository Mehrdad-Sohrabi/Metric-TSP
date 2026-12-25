import Reservations.ProposalRequired
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Locating positive residuals in the physical proposal ledger
After automatic selection, every positive entry is root-free. Small
entries can only involve two or three large children. An ordinary
small two-pole entry with no overloaded split has excess below .093.
Activated entries require the actual incoming threshold.
-/
noncomputable section
namespace Reservations.Review.Initial.Access
open TSPGap RecursiveTSP RecursiveTSP.Pricing Assembly Finset Classical
  Column Grid Bands.Schedules Laminar Reservations.Directed HeadPole
open Laminar.HeadSite.Access Laminar.HeadSite Reservations.Exterior.Proposals
open Reservations.Exterior.Exchange Reservations.Exterior.Trees
set_option maxHeartbeats 4100000
set_option maxRecDepth 6800
variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
variable {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
  (C : ChildTrees (ProjectionBound.band c x s hs))
  {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀)
local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx
local notation "𝕟" => Nat.succ_pos n
local notation "𝕣" => Fin.last n
variable (en : Piece (n+1) → Prop) (m a : Piece (n+1) → ℝ)
local notation "𝕄" => actual 𝕟 C 𝕃 hc ht (T:=K₀) en
local notation "δ" => perRegion hc hx C ht en m a


local notation "𝔹" => selectedList hc hx C ht en m a
local notation "𝕁" => residual hc hx C ht en m a (𝔹)
variable (P : (ProjectionBound.band c x s hs).Region)
local notation "E" => Grid.excess x P.P
local notation "D" => 𝕄 P
local notation "G" => edgeGraph (C.tree P)

theorem free_positive (h : 0 < 𝕁 P) (hn : ¬(P.P ∈ (𝕃).removals)) :
    𝕣 ∉ P.P ∧ 0 < parentGap 𝕟 C 𝕃 hc ht (T:=K₀) P := by
  have hh := h.trans_le (residual_le hc hx C ht en m a (𝔹) P)
  rw [perRegion,activeDebt,ite_eq_right (fun h => hn h.1),add_zero,freeDebt] at hh
  split at hh
  · exact (lt_irrefl _ hh).elim
  rename_i h'
  exact ⟨fun h => h' (.inl h),hh⟩

theorem removed_positive (h : 0 < 𝕁 P) (hr : (P.P ∈ (𝕃).removals)) :
    E ≤ 0.24 ∧ (3 + (Column.phi:ℝ))*E < m P.P ∧ 0 < m P.P := by
  have hh := h.trans_le (residual_le hc hx C ht en m a (𝔹) P)
  have hg : 0 < claim x m a P.P := by
    by_contra ng
    simp only [perRegion,freeDebt,hr,or_true,ite_true,activeDebt,ng,and_false,ite_false,
      add_zero] at hh
    exact lt_irrefl _ hh
  rw [claim,gain] at hg
  split at hg
  · rename_i he
    have hm : (3 + (Column.phi:ℝ))*E < m P.P := by
      by_contra! nh
      rw [max_eq_left (sub_nonpos.mpr nh),mul_zero] at hg
      exact lt_irrefl _ hg
    exact ⟨he,hm,lt_of_le_of_lt (mul_nonneg (by norm_num [Column.phi] : 0 ≤ 3 + (Column.phi:ℝ))
      (parent_excess_nn P hx)) hm⟩
  exact (lt_irrefl _ hg).elim

theorem force_small (ha : ∀ U ∈ (𝕃).removals, 0 ≤ a U)
    (h : 0 < 𝕁 P) (hr : 𝕣 ∉ P.P) (he : E ≤ (y:ℝ)) :
    ((D).large.card = 2 ∨ (D).large.card = 3) ∧
      ((D).NoSplit G → E ≤ 0.24 ∧ ((P.P ∈ (𝕃).removals) ∨ E < 0.093)) := by
  by_cases hm : (P.P ∈ (𝕃).removals)
  · have hu := (removed_positive hc hx C ht en m a P h hm).1
    have hh := h.trans_le (residual_le hc hx C ht en m a (𝔹) P)
    obtain ⟨gap,_⟩ := outstanding 𝕟 C 𝕃 hc ht (T:=K₀) en m a P hr hu ha hh
    refine ⟨?_,fun _ => ⟨hu,.inl hm⟩⟩
    have hd := (D).fee_le_extra (HeadTripod.poleFee P) (fun u _ => HeadTripod.poleFee_nn P hx u)
    have eq := actual_excess 𝕟 C 𝕃 hc ht (T:=K₀) en P
    by_cases hs : (D).large.card ≤ 1
    · linarith only [(D).small hs,hd,parent_excess_nn P hx,gap,eq]
    by_cases hl : 4 ≤ (D).large.card
    · linarith only [(D).many hl,hd,gap,eq,hu]
    omega
  have hh := (free_positive hc hx C ht en m a P h hm).2
  obtain ⟨cnt,sub⟩ := gap_categories 𝕟 C 𝕃 hc ht (T:=K₀) P ⟨hr,hm,he⟩ hh
  rw [actual,ite_eq_right hm]
  exact ⟨cnt,fun no => ⟨(sub no).1.le.trans (by norm_num),.inr (sub no).1⟩⟩

theorem force_high (h : 0 < 𝕁 P) (he : 0.4 ≤ E) :
    ¬ (P.P ∈ (𝕃).removals) ∧ E < 2 ∧ ((𝕃).localPlan P).outside < Child.localRebate E ∧
    ∀ v ∈ (D).rem, ((𝕃).localPlan P).outside + (D).b v < Child.localRebate E := by
  have hn : ¬(P.P ∈ (𝕃).removals) := fun hm => by
    have hu := (removed_positive hc hx C ht en m a P h hm).1
    linarith only [he,hu]
  obtain ⟨hr,hf⟩ := free_positive hc hx C ht en m a P h hn
  rw [actual,ite_eq_right hn]
  exact ⟨hn,high_forces 𝕟 C 𝕃 hc ht (T:=K₀) P hr he hf⟩

end Reservations.Review.Initial.Access
#print axioms Reservations.Review.Initial.Access.force_small
#print axioms Reservations.Review.Initial.Access.force_high
