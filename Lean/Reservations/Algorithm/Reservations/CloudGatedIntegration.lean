import Reservations.CloudGatedFunds
import Reservations.CloudGatedMargin
import Reservations.CloudGatedCutoff
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Use a single account per region. Its regular margin funds all
special-wall bases except for the exposed loss, which becomes available
exactly when the corresponding wall is held. -/
noncomputable section
namespace Reservations.Laminar.ChainWalls.Pruned
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open HeadSite HeadSite.Access HeadT1
open scoped Classical
set_option maxHeartbeats 650000
set_option maxRecDepth 12000
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {T K₀ : Finset (Label (n+1))} (hn : 0 < n+1) (C : ChildTrees d)
    (L : d.Schedules hx) (hc : IsMetric c) (ht : IsKruskal (-c) K₀)
    (enable : RetRule (n+1)) (pick : (Piece (n+1) → Prop) → (P : d.Region) →
      Fin P.children.card → Fin P.children.card → Prop)
    (z : ℝ)
local notation "root" => Fin.last n
local notation "E" => everyEdge d hx
local notation "other" => pairOnCut (T:=T) hn C L hc ht
local notation "rule" => HeadTripod.Witness.rule (T:=T) hn C (E) hc ht (root) enable (other) pick
local notation "K" => procKeep x (root) (rule) z
local notation "Ws" => procWalls x (root) (rule) z
local notation "fees" => bill (T:=T) hn C L hc ht enable pick
local notation "rows" => HeadTripod.Rows C

local notation "sch" => switchRow hn C L hc ht (T:=T) (root) z


local notation "nextFee" => terminalPremium (T:=T) hn C L hc ht enable pick z

local notation "changeCost" => switchTotal hn C L hc ht (T:=T) (root)
local notation "changeMean" => switchMean hn C L hc ht (T:=T) (root)

local notation "flatFee" => fixedBase (T:=T) hn C L hc ht enable pick

variable (en stop : Piece (n+1) → Prop)
local notation "gain" => rowGain hn C L hc ht (T:=T) (root) en stop (rule) z
local notation "globalGain" => terminalGain hn C L hc ht (T:=T) (root) en stop (rule) (fees)

local notation "more" => paidExtra (T:=T) hn C L hc ht en

local notation "now" => instantAll (T:=T) hn C L hc ht enable pick
local notation "reserve" => reserveAll (T:=T) hn C L hc ht enable pick
local notation "track" => trailAll (T:=T) hn C L hc ht enable pick en


open HeadPole Column
local notation "pool" => purse (T:=T) hn C L hc ht enable pick
local notation "fresh" => fundNow (T:=T) hn C L hc ht enable pick
local notation "sp" => arrival hc d.u
local notation "D" => actual (T:=T) hn C L hc ht en
local notation "walls" => procWalls x (root) (rule)
variable (target : d.Region → ℝ)

theorem wall_due (hz : z ∈ Set.Ioo (0:ℝ) 1) (P : d.Region) (hp : P.P ∈ Ws)
    (full : target P + (gamma:ℝ) * (sp P.P * (Grid.excess x P.P * Child.distribution (Grid.excess x P.P))) ≤
        (gamma:ℝ) * (sp P.P * (Child.distribution (Grid.excess x P.P) * (D P).loss)))
    (saturated : ∀ q : HeadTripod.Rows C, exposed (T:=T) hn C L hc ht q enable pick P.P →
      q ∈ HeadTripod.active (T:=T) hn C (E) hc ht (root) (K) P) :
    sp P.P * (Grid.excess x P.P) ≤ instalment ((Grid.excess x P.P)) ((gamma:ℝ)*pool P - target P) z + fresh z P := by
  have localR := HeadTripod.Witness.local_rule (T:=T) hn C (E) hc ht (root) enable (other) pick
  obtain ⟨hr,_,_⟩ := procWalls_rule x (root) localR z hp
  have hi : z < 154 * (Grid.excess x P.P) := by
    have cut := not_initKeep_lt (mem_specialCells.mp hp).2 hr
    rw [cutSum_splitPoint_lift (root) P.P hr] at cut
    change z < 154 * Grid.excess x P.P
    rw [Grid.excess,ite_eq_right (show P.P ≠ univ from fun e => hr (e ▸ mem_univ _))]
    exact cut
  have bound := refund_covers (T:=T) hn C L hc ht enable pick z P en hr hz.1.le
    (mem_specialCells.mp hp).1 (fun q hq => active_cutoff (T:=T) hn C L hc ht q enable pick z P hp
      (saturated q hq))
  apply instalment_bound hz.1.le hi
  have le := full.trans (mul_le_mul_of_nonneg_left bound gamma_nn)
  rw [mul_add] at le
  rw [← add_sub_right_comm]
  exact le_sub_iff_add_le'.mpr le

theorem covered_layer
    (balanced : ∀ P, target P ≤ (gamma:ℝ) * pool P)
    (full : ∀ t ∈ Set.Ioo (0:ℝ) 1, ∀ P : d.Region, P.P ∈ walls t →
      target P + (gamma:ℝ) * (sp P.P * ((Grid.excess x P.P) * (Child.distribution (Grid.excess x P.P)))) ≤
        (gamma:ℝ) * (sp P.P * ((Child.distribution (Grid.excess x P.P)) * (D P).loss)))
    (saturated : ∀ t ∈ Set.Ioo (0:ℝ) 1, ∀ P : d.Region, P.P ∈ walls t →
      ∀ q : HeadTripod.Rows C, exposed (T:=T) hn C L hc ht q enable pick P.P → q ∈ HeadTripod.active (T:=T) hn C (E) hc ht (root) (procKeep x (root) (rule) t) P)
    (hz : z ∈ Set.Ioo (0:ℝ) 1) :
    flatFee z ≤ coverage (fun P : d.Region => Grid.excess x P.P) (fun P => (gamma:ℝ)*pool P - target P) z + now z := by
  let A := (univ : Finset d.Region).filter fun P => P.P ∈ Ws
  have eq : (Ws) = A.image Bands.Region.P := by
    ext U
    refine ⟨fun hu => ?_,fun hu => ?_⟩
    · obtain ⟨P,he⟩ := wall_region (T:=T) hn C L hc ht enable pick z hu
      exact mem_image.mpr ⟨P,mem_filter.mpr ⟨mem_univ _,he.symm ▸ hu⟩,he⟩
    obtain ⟨P,hp,rfl⟩ := mem_image.mp hu
    exact (mem_filter.mp hp).2
  unfold fixedBase
  rw [eq,sum_image Bands.Region.P_injective.injOn]
  refine le_trans ?_ (add_le_add le_rfl (fundNow_sum (T:=T) hn C L hc ht enable pick z hz.1.le))
  unfold coverage
  rw [← sum_add_distrib]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun P _ _ =>
    add_nonneg (instalment_nn (parent_excess_nn P hx) (sub_nonneg.mpr (balanced P)) z)
      (fundNow_nn (T:=T) hn C L hc ht enable pick z P hz.1.le)))
  exact sum_le_sum fun P hp => wall_due (T:=T) hn C L hc ht enable pick z en target
    hz P (mem_filter.mp hp).2 (full z hz P (mem_filter.mp hp).2)
      (saturated z hz P (mem_filter.mp hp).2)

theorem gated_integral
    (balanced : ∀ P, target P ≤ (gamma:ℝ) * pool P)
    (full : ∀ t ∈ Set.Ioo (0:ℝ) 1, ∀ P : d.Region, P.P ∈ walls t →
      target P + (gamma:ℝ) * (sp P.P * ((Grid.excess x P.P) * (Child.distribution (Grid.excess x P.P)))) ≤
        (gamma:ℝ) * (sp P.P * ((Child.distribution (Grid.excess x P.P)) * (D P).loss)))
    (saturated : ∀ t ∈ Set.Ioo (0:ℝ) 1, ∀ P : d.Region, P.P ∈ walls t →
      ∀ q : HeadTripod.Rows C, exposed (T:=T) hn C L hc ht q enable pick P.P → q ∈ HeadTripod.active (T:=T) hn C (E) hc ht (root) (procKeep x (root) (rule) t) P) :
    (∑ P, target P) ≤ (gamma:ℝ) * ((∫ z in (0:ℝ)..1, globalGain z) + more + changeMean) := by
  have cap := recovered_integral (T:=T) hn C L hc ht enable pick en stop
    (coverage (fun P : d.Region => Grid.excess x P.P) (fun P => (gamma:ℝ)*pool P - target P)) (coverage_integrable _ _)
    (fun t h => covered_layer (T:=T) hn C L hc ht enable pick t en target balanced full saturated h)
  have total := coverage_price (fun P : d.Region => Grid.excess x P.P) (fun P => (gamma:ℝ)*pool P - target P) (fun P => parent_excess_nn P hx)
    (fun P => sub_nonneg.mpr (balanced P))
  have bank := purse_sum (T:=T) hn C L hc ht enable pick
  rw [sum_sub_distrib,← mul_sum] at total
  linarith only [mul_le_mul_of_nonneg_left bank gamma_nn,total,mul_le_mul_of_nonneg_left cap gamma_nn]

end Reservations.Laminar.ChainWalls.Pruned
#print axioms Reservations.Laminar.ChainWalls.Pruned.gated_integral

