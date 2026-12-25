import Reservations.WallLowBalance
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


noncomputable section
namespace Reservations.Review.Initial.Access.LowWalls
open TSPGap RecursiveTSP RecursiveTSP.Pricing Assembly Finset Classical
  Column Grid Bands.Schedules Laminar Reservations.Directed HeadPole
open Laminar.HeadSite.Access Laminar.HeadSite Laminar.HeadT1 Reservations.Exterior.Proposals
open Reservations.Exterior.Exchange Reservations.Exterior.Trees
set_option maxHeartbeats 4500000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
variable {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
  (C : ChildTrees (ProjectionBound.band c x s hs))
  {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀)
local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx
local notation "𝕟" => Nat.succ_pos n
local notation "𝕣" => Fin.last n
local notation "𝔼" => everyEdge 𝔇 hx
variable (en : Piece (n+1) → Prop) (m a : Piece (n+1) → ℝ)
variable (P : (ProjectionBound.band c x s hs).Region)
local notation "D" => actual 𝕟 C 𝕃 hc ht (T:=K₀) en P
local notation "E" => Grid.excess x P.P
local notation "G" => edgeGraph (C.tree P)
local notation "F" => Child.distribution E

local notation "𝕀" => enlarged C 𝕃 en m
local notation "Bill" => jointOpenBill hc hx C ht en m a P
local notation "Enabled" => enable hc hx C ht en (Reservations.Review.Initial.Access.LowWalls.gated hc hx C ht en m a)
local notation "Picked" => pick hc hx C ht en (Reservations.Review.Initial.Access.LowWalls.gated hc hx C ht en m a)


local notation "𝕓" => mixedRate C 𝕃 en m a
local notation "Old" => gross_selectedList hc hx C ht en (𝕀) (𝕓)
local notation "δ" => gross_perRegion hc hx C ht en (𝕀) (𝕓) P
local notation "Gross" => gross_openBill hc hx C ht en m a P
local notation "𝕥" => Small.uncovered x P.P


variable (other : RetRule (n+1))
local notation "Rule" => HeadTripod.Witness.rule (T:=K₀) 𝕟 C 𝔼 hc ht 𝕣 Enabled other Picked
local notation "Keep" => procKeep x 𝕣 Rule
local notation "Active" => HeadTripod.active (T:=K₀) 𝕟 C 𝔼 hc ht 𝕣
local notation "Cut" => absentSecond hc hx C ht en P
local notation "Return" => fun z => Bill - headCoeff * (F * Cut (Keep z))

/-- Only the subset of active rows can change the subtracted second loss.
The default zero covers cells that are never discarded. -/
def thresholdValues : Finset ℝ :=
  insert 0 ((univ.filter fun S : Finset (HeadTripod.Rows C) =>
    0 < Bill ∧ E ≤ (Column.y:ℝ) ∧ 0 < regionBalance hc hx C ht en m a P ∧ ∃ z, ¬ Keep z P.P ∧ Active (Keep z) P = S).image fun S =>
      Bill - headCoeff * (F * ∑ i ∈ (D).live.filter (· ∉ S),
        ((∑ v ∈ (D).rem, (D).share i v) - (D).kept i)))

local notation "Values" => thresholdValues hc hx C ht en m a P other

def thresholdBonus := (Values).max' ⟨0,mem_insert_self ..⟩

local notation "Bonus" => thresholdBonus hc hx C ht en m a P other

theorem thresholdBonus_nonneg : 0 ≤ Bonus := by
  rw [thresholdBonus]
  apply le_max'
  exact mem_insert_self ..

theorem thresholdBonus_lower (due : 0 < Bill) (liveDebt : 0 < regionBalance hc hx C ht en m a P) (he : E ≤ (Column.y:ℝ))
    {z : ℝ} (hd : ¬ Keep z P.P) : (Return) z ≤ Bonus := by
  rw [thresholdBonus]
  apply le_max'
  rw [thresholdValues]
  refine mem_insert_of_mem (mem_image.mpr ⟨Active (Keep z) P,?_,rfl⟩)
  exact mem_filter.mpr ⟨mem_univ _,due,he,liveDebt,z,hd,rfl⟩

theorem thresholdBonus_attained (pos : 0 < Bonus) :
    0 < Bill ∧ E ≤ (Column.y:ℝ) ∧ 0 < regionBalance hc hx C ht en m a P ∧ ∃ z, ¬ Keep z P.P ∧ Bonus = (Return) z := by
  have hit : Bonus ∈ Values := max'_mem (Values) ⟨0,mem_insert_self ..⟩
  rw [thresholdValues] at hit
  obtain ⟨S,hS,hs⟩ := mem_image.mp ((mem_insert.mp hit).resolve_left pos.ne')
  obtain ⟨_,due,he,liveDebt,z,hd,eq⟩ := mem_filter.mp hS
  subst S
  exact ⟨due,he,liveDebt,z,hd,hs.symm⟩

theorem thresholdBonus_earns (pos : 0 < Bonus) :
    Earns hc hx C ht en m a P other Bonus := by
  obtain ⟨due,he,liveDebt,z,hd,eq⟩ := thresholdBonus_attained hc hx C ht en m a P other pos
  exact ⟨due,he,liveDebt,z,hd,eq.le⟩

theorem thresholdBonus_zero (kept : ∀ z : ℝ, Keep z P.P) : Bonus = 0 := by
  refine le_antisymm (le_of_not_gt fun pos => ?_) (thresholdBonus_nonneg hc hx C ht en m a P other)
  obtain ⟨_,_,_,z,hd,_⟩ := thresholdBonus_attained hc hx C ht en m a P other pos
  exact hd (kept z)

variable (ok : Laminar.HeadSite.Access.FinalCredit C (provided (ProjectionBound.band c x s hs) hx) m en)
    (ha : ∀ U ∈ (provided (ProjectionBound.band c x s hs) hx).removals, a U ∈ Set.Icc (0:ℝ) 1)
    (choices : ∀ U ∈ (provided (ProjectionBound.band c x s hs) hx).removals,
      Small.Survivor.Choice (Grid.excess x U) (a U))

include ok ha choices

theorem threshold_saving (hn2 : 2 ≤ n) (unit : lpCost c x = 1) :
    (∑ Q : (𝔇).Region, Q.price * thresholdBonus hc hx C ht en m a Q other) ≤
      gross_openTotal hc hx C ht en m a + siteAdjustments hx C en m a -
        changeTotal hc hx C en m a - grossBalance hc hx C ht en (𝕀) (𝕓) (tourOpt c) :=
  bid_saving hc hx C ht en m a ok ha choices other
    (fun Q => thresholdBonus hc hx C ht en m a Q other) hn2 unit
    (fun Q => thresholdBonus_earns hc hx C ht en m a Q other)

end Reservations.Review.Initial.Access.LowWalls
#print axioms Reservations.Review.Initial.Access.LowWalls.threshold_saving
#print axioms Reservations.Review.Initial.Access.LowWalls.thresholdBonus_lower
