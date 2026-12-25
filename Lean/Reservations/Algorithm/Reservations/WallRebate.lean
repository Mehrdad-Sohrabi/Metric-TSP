import Reservations.WallConcrete
import Reservations.WallSignedNet
import Reservations.SiteAccessMute
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
For the same schedule and original links, compare a changed
retention to the access plan. Clearing at a removed member that
contains the root is identical in both prices. At every other
member the only extra restoration is at a previously muted site.
-/
noncomputable section
namespace Reservations.Laminar.HeadSite.Access
open TSPGap RecursiveTSP Finset Classical Grid Bands HeadT1
set_option maxHeartbeats 1600000
set_option maxRecDepth 8700
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {T K₀ : Finset (Label n)} (hn : 0 < n) (C : ChildTrees d)
  (L : d.Schedules hx) (hc : IsMetric c) (ht : IsKruskal (-c) K₀)
  (root : Fin n) (en stop : Piece n → Prop)

def mutedRestore (U : Piece n) :=
  if muted L root en stop U then HeadT1.restore (Grid.excess x U) else 0

def mutedTotal :=
  ∑ U ∈ members c ∩ L.removals, arrival hc d.u U * mutedRestore L root en stop U

theorem after_root (U : Piece n) :
    afterField C L root en stop U = rootSpending C root U - mutedRestore L root en stop U := by
  by_cases h : root ∈ U
  · have off : ¬ muted L root en stop U := fun h' => h'.2.1 h
    simp [afterField,rootSpending,mutedRestore,h,off]
  by_cases off : muted L root en stop U <;>
    simp [afterField,rootSpending,mutedRestore,uncharged,h,off]

theorem retained_root :
    Reservations.Laminar.HeadSite.Access.retainedNeed hn C L hc ht (T:=T) root en stop - rootNeed hn C L hc ht (T:=T) root =
      (∑ r, recover hn C L hc ht (T:=T) root en stop r) - mutedTotal L hc root en stop := by
  rw [recover_eq]
  unfold Reservations.Laminar.HeadSite.Access.retainedNeed rootNeed mutedTotal
  have cancel (a b c : ℝ) : (a + b) - (a + c) = b - c := by ring
  rw [cancel,← sum_sub_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun U _ => ?_
  rw [Reservations.Laminar.HeadSite.Access.retainedOpening,rootOpening,after_root]
  ring

end Reservations.Laminar.HeadSite.Access
end

noncomputable section
namespace Reservations.Manuscript
open TSPGap RecursiveTSP Assembly Review Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed Exterior.CertKernel
open Laminar.HeadSite Laminar.HeadSite.Access Assembly.SiteRequests.Selection
set_option maxHeartbeats 1800000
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
variable {Z : SiteRequests (provided (ProjectionBound.band c x s hs) hx)}
  (H : Z.Selection) (far : Fin (provided (ProjectionBound.band c x s hs) hx).m → Piece (n+1) → ℝ)
  (en : Fin (provided (ProjectionBound.band c x s hs) hx).m → Piece (n+1) → Prop)
local notation "before" => Reservations.Laminar.HeadSite.Access.retainedNeed 𝕟 C (𝕃) hc ht (T:=K₀) (𝕣) (extraEnabled (𝕃) en) (H.stopAt far)


open Review.Initial.Access.LowWalls
variable (m : Activation (n+1))
local notation "onCell" => extraEnabled (𝕃) en
local notation "enabled" => enable hc hx C ht (onCell) m
local notation "selected" => pick hc hx C ht (onCell) m
local notation "avg" => ChainWalls.mean 𝕟 C (𝕃) hc ht ht (enabled) (selected) hn2

local notation "rule" => HeadTripod.Witness.rule (T:=K₀) 𝕟 C (𝔼) hc ht (𝕣) (enabled)
  (pairOnCut (T:=K₀) 𝕟 C (𝕃) hc ht) (selected)
local notation "fees" => ChainWalls.bill (T:=K₀) 𝕟 C (𝕃) hc ht (enabled) (selected)


local notation "netPrice" => ChainWalls.signedNet 𝕟 C (𝕃) hc ht (T:=K₀) (𝕣) (rule) (fees)
local notation "recovered" => Laminar.HeadSite.Access.recover 𝕟 C (𝕃) hc ht
    (T:=K₀) (𝕣) (onCell) (H.stopAt far)

/-- The old access credit and the price of reviving the muted
tails are on opposite sides of the comparison. -/
theorem wallSaving_earned :
    (gamma:ℝ) * ((∑ r, recovered r) - mutedTotal (𝕃) hc (𝕣) (onCell) (H.stopAt far) -
        (∫ z in (0:ℝ)..1, netPrice z)) -
      atSites (𝕃) (H.lowRefund far en) ≤ wallSaving hc hx C ht hn2 H far en m := by
  refine le_trans ?_ (le_max_right _ _)
  refine sub_le_sub (mul_le_mul_of_nonneg_left ?_ HeadPole.gamma_nn) le_rfl
  rw [← retained_root 𝕟 C (𝕃) hc ht (T:=K₀) (𝕣) (onCell) (H.stopAt far)]
  have paid := ChainWalls.signedNet_estimate 𝕟 C (𝕃) hc ht ht (𝕣) (rule) (fees) hn2
    (ChainWalls.bill_nn (T:=K₀) 𝕟 C (𝕃) hc ht (enabled) (selected))
  unfold ChainWalls.mean
  linarith only [paid]

end Reservations.Manuscript
#print axioms Reservations.Laminar.HeadSite.Access.retained_root
#print axioms Reservations.Manuscript.wallSaving_earned
