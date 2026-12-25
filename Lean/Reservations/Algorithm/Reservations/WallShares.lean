import Reservations.ProposalNextSupport
import Reservations.ProposalNextRowBudget
import Reservations.HeadWitness
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# §8. From the normalized proposal matrix to retention before a split

The proposal matrix divides expected shares by a discard probability.
At a fixed threshold a row may have stopped at a strict ancestor.
The direct rows avoid this problem. At a removed cell every positive
row is direct. At a remaining cell the result identifies the particular
missing rows for which a new joint estimate is needed.

The portion schedule is "everyEdge", as in SiteHeadShadow.site_portions.
The actual removal schedule still determines the rows and the poles.
-/

noncomputable section

namespace Reservations.Laminar.HeadSite.Access
open HeadT1
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins HeadPole
open scoped Classical
set_option maxRecDepth 6500
set_option maxHeartbeats 3600000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
variable (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)
  (root : Fin n) (P : d.Region)
local notation "𝔼" => everyEdge d hx
local notation "𝔽" => ofBands d hn
local notation "𝔸" => regionNode hn P
local notation "W" => siteWeights C L hc hK (T := T) root
local notation "D" => cellOf hn C W
local notation "J" => site_rowShare hn C L hc hK (T:=T) root P
local notation "𝕄" => shares C 𝔼 hc hK (T:=T) root
local notation "F" => Child.distribution (Grid.excess x P.P)

/-- The normalized weight at a visit is at most the cleared mass.
The pointwise upper bound also holds when a cell has zero discard probability. -/
theorem wall_share (r : HeadTripod.Rows C) (B : Piece n) :
    J r B / F ≤ 𝕄 r.1 r.2 B := by
  have nn := shares_nn C 𝔼 hc hK (T:=T) root r.1 r.2 B
  by_cases h : 0 < J r B / F
  swap
  · exact (not_lt.mp h).trans nn
  rcases (F_nn (parent_excess_nn P hx)).eq_or_lt with hf|hf
  · rw [← hf,div_zero]
    exact nn
  obtain ⟨i,hi,he⟩ := reached_of_positive hn C L hc hK root P r B h
  rw [div_le_iff₀ hf]
  unfold site_rowShare site_visitRow
  split
  · exact mul_nonneg nn hf.le
  rename_i hcl
  rw [sum_eq_single_of_mem i hi,ite_eq_left he]
  · have hreach := reach_le (hx := hx) hn C W root r.1 r.2 hcl (le_refl i)
    rw [he] at hreach
    exact mul_le_mul_of_nonneg_left hreach nn
  intro k _ hk
  apply ite_eq_right
  intro hit
  have hch : ((𝔽).children (D r.1 r.2 i)).Nonempty := by
    obtain ⟨u,hu⟩ := P.upper.nonempty
    obtain ⟨V,hV,_⟩ := P.children_cover hu
    rw [he]
    exact region_children hn P V hV
  exact hk (Family.freeSeq_inj hch (hit.trans he.symm))

/-- No decision at a strict ancestor can intercept a direction
whose original destination is the wall itself. -/
theorem direct_active (K : Piece n → Prop) (r : HeadTripod.Rows C)
    (hd : destination C r = P.P) :
    r ∈ HeadTripod.active (T:=T) hn C 𝔼 hc hK root K P := by
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  have h := starOf_eq_of_keep hn (hsingle := aboveKeep_single K P.P)
    (paidAdj C r.1) (commonW (T:=T) C 𝔼 hc hK root r.1) root r.2 (k:=0)
    (show aboveKeep K P.P (destination C r) from .inl hd)
  exact (congrArg Subtype.val h).trans hd

end Reservations.Laminar.HeadSite.Access

#print axioms Reservations.Laminar.HeadSite.Access.wall_share
#print axioms Reservations.Laminar.HeadSite.Access.direct_active
