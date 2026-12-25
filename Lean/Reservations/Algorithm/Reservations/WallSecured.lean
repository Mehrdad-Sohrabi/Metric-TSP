import Reservations.WallGroupedRebate
import Reservations.WallHeldDebit
import Reservations.WallBalance
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
Discharge the positive balances at removed, high and retained middle regions
against the original incoming directions. The policy uses the
enlarged activation amount throughout. Only other regions and
the explicit change of wall costs remain.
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


def middleHeld (P : (𝔇).Region) : Prop :=
  (Column.y:ℝ) < Grid.excess x P.P ∧
    ∀ t ∈ Set.Ioo (0:ℝ) 1, procKeep x (𝕣) (rule) t P.P

def securedWalls :=
  (univ : Finset (𝔇).Region).filter fun P =>
    0 < debt P ∧ (P.P ∈ (𝕃).removals ∨ 0.4 ≤ Grid.excess x P.P ∨ middleHeld hc hx C ht en m a P)

def earnedAt (P : (𝔇).Region) :=
  debt P + offset P + (gamma:ℝ) * (sp P.P * allowance P)

local notation "good" => securedWalls hc hx C ht en m a
local notation "earn" => earnedAt hc hx C ht en m a

variable (ok : Laminar.HeadSite.Access.FinalCredit C (provided (ProjectionBound.band c x s hs) hx)
      m (extraEnabled (provided (ProjectionBound.band c x s hs) hx) en))
    (ha : ∀ U ∈ (provided (ProjectionBound.band c x s hs) hx).removals, a U ∈ Set.Icc (0:ℝ) 1)
include ok ha

theorem secured_kept {P : (𝔇).Region} (hp : P ∈ good)
    {t : ℝ} (ht' : t ∈ Set.Ioo (0:ℝ) 1) :
    procKeep x (𝕣) (rule) t P.P := by
  obtain ⟨_,pos,which⟩ := mem_filter.mp hp
  obtain ⟨pend,h⟩ := positive_screened hc hx C ht (onCell) m a P ok ha pos
  rcases h t ⟨ht'.1.le,ht'.2.le⟩ with initial|wall|⟨low,rem,other⟩
  · have hr := pend.1.1.1
    rw [Grid.excess,if_neg (show P.P ≠ univ from fun he => hr (he ▸ mem_univ _))] at initial
    apply (retProc_unfold _ _ _).mpr
    refine .inl (.inr (.inr ⟨hr,?_⟩))
    rw [cutSum_splitPoint_lift (𝕣) P.P hr]
    linarith only [initial]
  · exact (mem_specialCells.mp wall).1
  exact (((which.resolve_left rem).resolve_left low.not_ge).2 t ht')

theorem secured_credit {t : ℝ} (ht' : t ∈ Set.Ioo (0:ℝ) 1) :
    (∑ P ∈ good, earn P) ≤ ∑ P ∈ good, (gamma:ℝ) * paid t P := by
  refine sum_le_sum fun P hp => ?_
  obtain ⟨_,pos,which⟩ := mem_filter.mp hp
  refine held_clean_debit hc hx C ht (onCell) m a P ok ha (H.stopAt far) (rule) t pos
    (secured_kept hc hx C ht en m a ok ha hp ht') ?_
  exact which.imp_right fun h => h.elim
    (fun high => lt_of_lt_of_le (by norm_num [Column.y]) high) (fun mid => mid.1)

theorem wallSaving_secured :
    (∑ P ∈ good, earn P) - wallOverhead hc hx C ht H far en m a ≤
      wallSaving hc hx C ht hn2 H far en (raised) :=
  wallSaving_grouped hc hx C ht hn2 H far en m a (good)
    (fun _ ht' => secured_credit hc hx C ht H far en m a ok ha ht')

end Reservations.Manuscript
#print axioms Reservations.Manuscript.secured_kept
#print axioms Reservations.Manuscript.wallSaving_secured
