import Reservations.ProposalTodaySelected
import Reservations.ProposalTodayFree
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

noncomputable section
namespace Reservations.Review.Initial.Access
open TSPGap RecursiveTSP RecursiveTSP.Pricing Assembly Finset Classical
  Column Grid Bands.Schedules Laminar Reservations.Directed HeadPole
open Laminar.HeadSite.Access Laminar.HeadSite Reservations.Exterior.Proposals
open Reservations.Exterior.Exchange Reservations.Exterior.Trees
set_option maxHeartbeats 850000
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

variable (ok : Laminar.HeadSite.Access.FinalCredit C (provided (ProjectionBound.band c x s hs) hx) m en) (ha : ∀ U ∈ ((provided (ProjectionBound.band c x s hs) hx)).removals, a U ∈ Set.Icc (0:ℝ) 1)
  (choices : ∀ U ∈ ((provided (ProjectionBound.band c x s hs) hx)).removals, Small.Survivor.Choice (Grid.excess x U) (a U))

def leakBill :=
  if P ∈ (𝔹).regions ∧ P.P ∈ (𝕃).removals ∧ Small.Survivor.assigned E (a P.P) ∧ 0 < ℓ ∧ 0 < 𝕁 P
    then headCoeff*(1.26*ℓ) else 0

def openBill :=
  if P ∈ (𝔹).regions then 0 else 𝕁 P

include ok ha choices in
theorem mixed_local :
    𝕁 P ≤ openBill hc hx C ht en m a P + leakBill hc hx C ht en m a P := by
  rw [openBill,leakBill]
  by_cases on : P ∈ (𝔹).regions
  · rw [ite_eq_left on,zero_add]
    rcases le_or_gt (𝕁 P) 0 with h|h
    · refine h.trans ?_
      split
      next h' => exact mul_nonneg head_nn (mul_nonneg (by norm_num) h'.2.2.2.1.le)
      exact le_rfl
    obtain ⟨hm,hb,hl,hp⟩ := selected_payment hc hx C ht en m a P ok ha choices h on
    rw [ite_eq_left ⟨on,hm,hb,hl,h⟩]
    exact hp
  rw [ite_eq_right on,ite_eq_right (fun h => on h.1),add_zero]

def sumHeads :=
  (∑ P : (𝔇).Region, P.price *
    (openBill hc hx C ht en m a P + leakBill hc hx C ht en m a P)) - (poleCost:ℝ)*precision

include ok ha choices in
theorem mixed_remainder (hn2 : 2 ≤ n) (unit : lpCost c x = 1) :
    activationBalance hc hx C ht en (𝕀) (𝕓) (tourOpt c) ≤ sumHeads hc hx C ht en m a := by
  have ha' : ∀ U ∈ (𝕃).removals, 0 ≤ 𝕓 U :=
    fun U hU => (mixed_ok C 𝕃 en m a ok ha U hU).1
  refine (automatic_remainder hc hx C ht en (𝕀) (𝕓) hn2 unit ha').trans ?_
  exact sub_le_sub (sum_le_sum fun P _ => mul_le_mul_of_nonneg_left
    (mixed_local hc hx C ht en m a P ok ha choices) ((𝔇).positive P.level).le) le_rfl

end Reservations.Review.Initial.Access
#print axioms Reservations.Review.Initial.Access.selected_payment
#print axioms Reservations.Review.Initial.Access.mixed_remainder
