import Reservations.HeadT1Clear
import Reservations.HeadT1Joint
import Reservations.HeadT1Skipped
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Proposition head:sum, payments through Lemma head:joint

The remaining liability is expressed in terms of the loss weights, the
top region and the site bills. The clearing and restoration integrals,
the nonmixed exterior bill and all candidate deductions have been
accounted for. The inequality is for the actual Initial.charge in the
manuscript pricing target, with no extra assumptions on the trees.
-/
noncomputable section
namespace Reservations.Review.Initial
open TSPGap RecursiveTSP Assembly Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed
set_option maxHeartbeats 4000000

variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
variable {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
  (C : ChildTrees (ProjectionBound.band c x s hs))
  {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀) (hn2 : 2 ≤ n+1)

local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx
local notation "𝕣" => Fin.last n

def localRoom (U : Finset (Fin (n+1))) : ℝ :=
  (𝕃).atFinal HeadPole.jointDue U +
    (gamma:ℝ)*(Child.localTerm (Child.coeff (Grid.excess x U)) (Grid.excess x U) -
      HeadT1.rootOrRestore x 𝕣 U)

theorem joint_local :
    (cQ:ℝ)*(∑ P : (𝔇).Region, P.price*(𝕃).smallPart P) +
      Grid.bill hc (𝔇).u (𝕃).removals (localRoom (c := c) (s := s) (hs := hs) hx) +
      (gamma:ℝ)*Grid.bill hc (𝔇).u (𝕃).removals (HeadT1.rootOrRestore x 𝕣) ≤
      Grid.bill hc (𝔇).u (𝕃).removals (fun U => Child.joint (Grid.excess x U) +
        (gamma:ℝ)*Child.localTerm (Child.coeff (Grid.excess x U)) (Grid.excess x U)) := by
  have h := HeadPole.schedule_joint 𝕃 hc
  rw [← (𝕃).atFinal_bill hc HeadPole.jointDue] at h
  have he : Grid.bill hc (𝔇).u (𝕃).removals (localRoom (c := c) (s := s) (hs := hs) hx) +
      (gamma:ℝ)*Grid.bill hc (𝔇).u (𝕃).removals (HeadT1.rootOrRestore x 𝕣) =
      Grid.bill hc (𝔇).u (𝕃).removals ((𝕃).atFinal HeadPole.jointDue) +
      Grid.bill hc (𝔇).u (𝕃).removals (fun U =>
        (gamma:ℝ)*Child.localTerm (Child.coeff (Grid.excess x U)) (Grid.excess x U)) := by
    unfold Grid.bill localRoom
    rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl fun U _ => by ring
  rw [add_assoc,he,← add_assoc]
  refine (add_le_add h le_rfl).trans_eq ?_
  unfold Grid.bill
  rw [← sum_add_distrib]
  exact sum_congr rfl fun U _ => (mul_add _ _ _).symm

/-- The finite remaining liability, in §8's units before multiplication by t. -/
def remaining (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin (n+1)) → ℝ) (β : ℝ) : ℝ :=
  (gamma:ℝ)*(4*HeadT1.top (𝔇) + losses hc hx C ht W) + atSites 𝕃 (memberCharge 𝕃) -
    ((mu:ℝ)*gamma*(𝕃).exterior + (poleCost:ℝ)*(3/2-β+precision) +
      HeadT1.gaps hc x (𝔇).u +
      Grid.bill hc (𝔇).u (𝕃).removals (localRoom (c := c) (s := s) (hs := hs) hx))

theorem charge_le_remaining
    (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin (n+1)) → ℝ) (β : ℝ) :
    charge hc hx C ht hn2 β ≤ remaining hc hx C ht W β := by
  have h₁ := (𝕃).plain_debit hc
  have h₂ := HeadT1.paper_gap hc 𝕃
  have h₄ := joint_local (s := s) (hs := hs) hc hx
  have h₅ := mul_le_mul_of_nonneg_left (mean_le_remaining hc hx C ht hn2 W) HeadPole.gamma_nn
  unfold charge remaining
  rw [PricedHead.head_split hc 𝕃]
  linarith only [h₁,h₂,h₄,h₅]

end Reservations.Review.Initial
