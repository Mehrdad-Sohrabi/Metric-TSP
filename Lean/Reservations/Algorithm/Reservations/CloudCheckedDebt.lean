import Reservations.CloudGatedActive
import Reservations.CloudGatedIntegration
import Reservations.CloudWallResidual
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The positive-balance test is redundant in the executable activation. -/
noncomputable section
namespace Reservations.Manuscript
open TSPGap RecursiveTSP Assembly Review Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed Exterior.CertKernel
open Laminar.HeadSite Laminar.HeadSite.Access Assembly.SiteRequests.Selection
set_option maxHeartbeats 4200000
set_option maxRecDepth 11500
variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
    {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
    (C : ChildTrees (ProjectionBound.band c x s hs)) {K₀ : Finset (Label (n+1))}
    (ht : IsKruskal (-c) K₀) (hn2 : 2 ≤ n+1)
local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx
local notation "𝕟" => Nat.succ_pos n
local notation "𝕣" => Fin.last n
local notation "𝔼" => everyEdge (𝔇) hx
variable (en : Fin (provided (ProjectionBound.band c x s hs) hx).m → Piece (n+1) → Prop)
open Review.Initial.Access.LowWalls
variable (m a : Piece (n+1) → ℝ)
local notation "onCell" => extraEnabled (𝕃) en
local notation "raised" => Reservations.Review.Initial.Access.LowWalls.gated hc hx C ht (onCell) m a
open Review.Initial.Access
local notation "debt" => regionBalance hc hx C ht (onCell) m a
local notation "offset" => fundedAt hc hx C ht (onCell) m a
local notation "allowance" => retainedAllowance hc hx C ht (onCell)
local notation "sp" => arrival hc (Bands.u (𝔇))
open HeadPole
local notation "good" => securedWalls hc hx C ht en m a
local notation "E" => Grid.excess x
local notation "D" => actual (T:=K₀) 𝕟 C 𝕃 hc ht (onCell)
variable (ok : Laminar.HeadSite.Access.FinalCredit C (provided (ProjectionBound.band c x s hs) hx)
      m (extraEnabled (provided (ProjectionBound.band c x s hs) hx) en))
    (ha : ∀ U ∈ (provided (ProjectionBound.band c x s hs) hx).removals, a U ∈ Set.Icc (0:ℝ) 1)

include ok ha


/-- Every positive balance passes both executable screens. -/
theorem audited_of_positive (P : (𝔇).Region) (pos : 0 < debt P) :
    audited hc hx C ht (onCell) P := by
  have pending := positive_balance hc hx C ht (onCell) m a P ok ha pos
  have hr := pending.1.1.1
  constructor
  · have retained := region_loss_credit hc hx C ht (onCell) m a P ok ha pos
    have base := ChainWalls.base_nn hc (𝕣) P hr
    have refund := mul_nonneg base (childReturn_nn 𝕃 P.P)
    have charge := fundedAt_nonneg hc hx C ht (onCell) m a P
    by_contra! short
    have limit : Child.distribution (E P.P) * (D P).loss ≤ allowance P := by
      apply le_trans _ (secured_rate hc hx C ht en P)
      rw [mul_comm (E P.P)]
      exact mul_le_mul_of_nonneg_left short.le (F_nn (parent_excess_nn P hx))
    have bound := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left limit base) gamma_nn
    linarith only [retained,pos,charge,refund,bound]
  rintro ⟨_,hm,lo,_,kind⟩
  apply commonAt_of_tested 𝕟 C 𝕃 hc ht P _ hr
  rcases lt_or_ge (E P.P) 0.4 with low|hi
  · have three := kind.resolve_left low.not_ge
    have due := middle_due hc hx C ht (onCell) m a P hr hm pos
    exact ((middle_pair_or_wall 𝕟 C 𝕃 hc ht P hr hm lo low due).resolve_left
      (by omega)).2.2
  exact (pending.2.1.resolve_left hi.not_gt).1

theorem audit_gate (U : Piece (n+1)) :
    (raised).due U ↔ ∃ P : (𝔇).Region, P.P = U ∧ audited hc hx C ht (onCell) P := by
  constructor
  · rintro ⟨P,rfl,h⟩
    exact ⟨P,rfl,h.elim (audited_of_positive hc hx C ht en m a ok ha P) id⟩
  rintro ⟨P,rfl,h⟩
  exact ⟨P,rfl,.inr h⟩

end Reservations.Manuscript
#print axioms Reservations.Manuscript.audit_gate
