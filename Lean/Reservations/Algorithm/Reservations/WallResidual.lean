import Reservations.WallSecured
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
Isolate the remaining low cells after deducting the rebate for
removed, high and retained middle cells. The exact complement retains all
negative balances, even at regions outside the screened family.
-/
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
local notation "before" => retainedNeed 𝕟 C (𝕃) hc ht (T:=K₀) (𝕣) (extraEnabled (𝕃) en) (H.stopAt far)


open Review.Initial.Access.LowWalls
variable (m a : Piece (n+1) → ℝ)
local notation "onCell" => extraEnabled (𝕃) en
local notation "raised" => Reservations.Review.Initial.Access.LowWalls.gated hc hx C ht (onCell) m a
local notation "enabled" => enable hc hx C ht (onCell) (raised)
local notation "selected" => pick hc hx C ht (onCell) (raised)
local notation "avg" => ChainWalls.mean 𝕟 C (𝕃) hc ht ht (enabled) (selected) hn2

local notation "rule" => HeadTripod.Witness.rule (T:=K₀) 𝕟 C (𝔼) hc ht (𝕣) (enabled)
  (pairOnCut (T:=K₀) 𝕟 C (𝕃) hc ht) (selected)
local notation "fees" => ChainWalls.bill (T:=K₀) 𝕟 C (𝕃) hc ht (enabled) (selected)




open Review.Initial.Access
local notation "debt" => regionBalance hc hx C ht (onCell) m a
local notation "offset" => fundedAt hc hx C ht (onCell) m a
local notation "allowance" => retainedAllowance hc hx C ht (onCell)
local notation "sp" => arrival hc (Bands.u (𝔇))
local notation "paid" => directCredit 𝕟 C (𝕃) hc ht (T:=K₀) (onCell) (H.stopAt far) (rule)


local notation "good" => securedWalls hc hx C ht en m a
local notation "earn" => earnedAt hc hx C ht en m a

def screenedRemainder :=
  ∑ P ∈ univ \ (good), debt P

def securedReturns :=
  ∑ P ∈ good, (offset P + (gamma:ℝ) * (sp P.P * allowance P))

def outstandingWalls :=
  (univ : Finset (𝔇).Region).filter fun P =>
    0 < debt P ∧ P.P ∉ (𝕃).removals ∧ Grid.excess x P.P < 0.4 ∧ ¬middleHeld hc hx C ht en m a P

local notation "unpaid" => outstandingWalls hc hx C ht en m a

theorem remainder_bound :
    screenedRemainder hc hx C ht en m a ≤ ∑ P ∈ unpaid, debt P := by
  have sub : (unpaid) ⊆ univ \ (good) := by
    intro P h
    obtain ⟨_,_,nr,lo,pair⟩ := mem_filter.mp h
    exact mem_sdiff.mpr ⟨mem_univ _,fun hg => ((mem_filter.mp hg).2.2).elim nr (fun h => h.elim lo.not_ge pair)⟩
  have nn : (∑ P ∈ (univ \ (good)) \ (unpaid), debt P) ≤ 0 := by
    refine sum_nonpos fun P h => le_of_not_gt fun pos => (mem_sdiff.mp h).2 ?_
    have bad := (mem_sdiff.mp (mem_sdiff.mp h).1).2
    exact mem_filter.mpr ⟨mem_univ _,pos,
      fun rem => bad (mem_filter.mpr ⟨mem_univ _,pos,.inl rem⟩),
      lt_of_not_ge fun high => bad (mem_filter.mpr ⟨mem_univ _,pos,.inr (.inl high)⟩),
      fun mid => bad (mem_filter.mpr ⟨mem_univ _,pos,.inr (.inr mid)⟩)⟩
  rw [sum_sdiff_eq_sub sub] at nn
  exact sub_nonpos.mp nn

variable (ok : Laminar.HeadSite.Access.FinalCredit C (provided (ProjectionBound.band c x s hs) hx)
      m (extraEnabled (provided (ProjectionBound.band c x s hs) hx) en))
    (ha : ∀ U ∈ (provided (ProjectionBound.band c x s hs) hx).removals, a U ∈ Set.Icc (0:ℝ) 1)
include ok ha

theorem outstanding_screened {P : (𝔇).Region} (h : P ∈ unpaid) :
    screenedRegion hc hx C ht (onCell) m a P :=
  positive_screened hc hx C ht (onCell) m a P ok ha (mem_filter.mp h).2.1

theorem outstanding_witness {P : (𝔇).Region} (h : P ∈ unpaid)
    (lo : (Column.y:ℝ) < Grid.excess x P.P) :
    ∃ t ∈ Set.Ioo (0:ℝ) 1, ¬procKeep x (𝕣) (rule) t P.P ∧
      liveMiddleTest hc hx C ht (onCell) m a t P := by
  obtain ⟨_,pos,_,hi,off⟩ := mem_filter.mp h
  have missed : ¬∀ t ∈ Set.Ioo (0:ℝ) 1, procKeep x (𝕣) (rule) t P.P :=
    fun kept => off ⟨lo,kept⟩
  push Not at missed
  obtain ⟨t,inside,drop⟩ := missed
  have hp := positive_balance hc hx C ht (onCell) m a P ok ha pos
  exact ⟨t,inside,drop,live_middle_test hc hx C ht (onCell) m a t P hp pos lo hi drop⟩

theorem wall_residual :
    (∑ P, debt P) - wallSaving hc hx C ht hn2 H far en (raised) ≤
      screenedRemainder hc hx C ht en m a + wallOverhead hc hx C ht H far en m a -
      securedReturns hc hx C ht en m a := by
  have eq : (∑ P ∈ good, earn P) = (∑ P ∈ good, debt P) + securedReturns hc hx C ht en m a := by
    unfold securedReturns
    rw [← sum_add_distrib]
    exact sum_congr rfl fun _ _ => add_assoc _ _ _
  have paidBound := wallSaving_secured hc hx C ht hn2 H far en m a ok ha
  rw [eq] at paidBound
  unfold screenedRemainder
  linarith only [paidBound,sum_sdiff (f:=(debt)) (subset_univ (good))]

end Reservations.Manuscript
#print axioms Reservations.Manuscript.wall_residual
#print axioms Reservations.Manuscript.remainder_bound
