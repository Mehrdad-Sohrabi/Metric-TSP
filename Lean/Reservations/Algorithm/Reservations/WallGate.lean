import Reservations.CloudCheckedCommon
import Reservations.RegionalCreditBalance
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
local notation "𝕗" => portionAt (T:=K₀) C 𝔼 hc ht
local notation "𝕄" => shares C 𝔼 hc ht (T:=K₀) 𝕣
variable (en : Piece (n+1) → Prop) (m a : Piece (n+1) → ℝ)

/-- The incoming amount is fixed before clearing. The loss and two-source
tests admit every positive balance. Additional selected walls pay for
themselves using their screened loss. -/
structure Activation (N : ℕ) where
  amount : Piece N → ℝ
  due : Piece N → Prop

def audited (R : (𝔇).Region) : Prop :=
  Grid.excess x R.P ≤ (actual (T:=K₀) 𝕟 C 𝕃 hc ht en R).loss ∧
    (ruleTwoRange (T:=K₀) 𝕟 C 𝕃 hc ht R →
      commonAt (T:=K₀) (hx:=hx) 𝕟 C hc ht R (aboveKeep (fun _ => False) R.P))

def gated : Activation (n+1) :=
  ⟨enlarged C 𝕃 en m, fun U => ∃ R : (𝔇).Region,
    R.P = U ∧ (0 < regionBalance hc hx C ht en m a R ∨ audited hc hx C ht en R)⟩

variable (act : Activation (n+1))
variable (P : (ProjectionBound.band c x s hs).Region)
local notation "D" => actual 𝕟 C 𝕃 hc ht (T:=K₀) en P
local notation "E" => Grid.excess x P.P
local notation "G" => edgeGraph (C.tree P)
local notation "J" => site_rowShare 𝕟 C 𝕃 hc ht (T:=K₀) 𝕣 P
local notation "F" => Child.distribution E
variable (K : Piece (n+1) → Prop)
local notation "𝕂" => aboveKeep K P.P
local notation "𝔸" => HeadTripod.active (T:=K₀) 𝕟 C 𝔼 hc ht 𝕣 K P
local notation "𝕆" => HeadTripod.observed (T:=K₀) 𝕟 C 𝔼 hc ht 𝕣 K P
local notation "𝕋" => flexTotal 𝕟 C 𝕗 𝕣 𝕂 P.P P
local notation "𝕧" => HeadTripod.Witness.amount (T:=K₀) 𝕟 C 𝔼 hc ht 𝕣 𝕂 P
local notation "𝔹₀" => flexAmount 𝕟 C 𝕃 hc ht (T:=K₀) en P

variable {p q : Fin P.children.card} {r : HeadTripod.Rows C}
local notation "𝕦" => omitted hc hx C ht en P K
local notation "𝕊" => missingRows hc hx C ht en P K
/-- §8 gate for a remaining or removed cell. The incoming mass parameter
must be the pre-clearing supplementary amount or a proved lower bound. -/
def allowed : Prop :=
  E ≤ 2 ∧ (2 ≤ (D).large.card ∨ 0.4 ≤ E) ∧
  act.due P.P ∧ (P.P ∈ (𝕃).removals → E < 0.24 ∧ 3 * E ≤ act.amount P.P)

def enable : RetRule (n+1) :=
  fun _ U => ∃ R : (𝔇).Region, R.P = U ∧ allowed hc hx C ht en act R

/-- We test the first edge from a pole on the path to the other pole.
The retained split is chosen from these candidates. -/
def pick (A : Piece (n+1) → Prop) (R : (𝔇).Region) (u v : Fin R.children.card) : Prop :=
  allowed hc hx C ht en act R ∧ allCuts hc hx C ht R A u v ∧
    ((R.P ∈ (𝕃).removals ∨ Grid.excess x R.P < 0.093) ∨
      ((Column.y:ℝ) < Grid.excess x R.P ∧ Grid.excess x R.P < 0.4)) ∧
    ∃ w, u ≠ w ∧ (actual 𝕟 C 𝕃 hc ht (T:=K₀) en R).large = {u,w} ∧
      ((edgeGraph (C.tree R)).deleteEdges {s(u,v)}).Reachable v w

/-- The ordinary coefficient is zero at the excluded right endpoint. -/
theorem coeff_endpoint : Sites.Low.coeff (0.24:ℚ) = 0 := by
  decide +kernel

/-- At e = 0.24 every positive request is premium. Even the larger
target 0.845 has no remaining incoming credit after the 3+φ deduction. -/
theorem fraction_endpoint (b M I : ℝ) (hb : 0 ≤ b) :
    Small.Survivor.fraction 0.24 b M I = 0 := by
  rcases hb.eq_or_lt with hz|hp
  · rw [Small.Survivor.fraction,←hz,zero_mul,zero_div]
  have premium : Small.Survivor.premium 0.24 b := by
    refine ⟨0.24,by norm_num,?_⟩
    rwa [coeff_endpoint,Rat.cast_zero]
  have cap : Small.Survivor.target 0.24 b M ≤ 0.845 := by
    rw [Small.Survivor.target,ite_eq_left premium]
    split
    · exact min_le_right _ _
    exact (min_le_right ..).trans (by norm_num)
  have empty : Small.Survivor.room 0.24 (Small.Survivor.target 0.24 b M) = 0 := by
    apply max_eq_left
    exact sub_nonpos.mpr (cap.trans (by norm_num [Column.phi]))
  rw [Small.Survivor.fraction,empty,mul_zero,zero_div]

local notation "𝕀" => enlarged C 𝕃 en m
local notation "𝕓" => mixedRate C 𝕃 en m a
local notation "Listed" => gross_selectedList hc hx C ht en (𝕀) (𝕓)
local notation "Residual" => gross_residual hc hx C ht en (𝕀) (𝕓) Listed
local notation "Bill" => jointOpenBill hc hx C ht en m a P

theorem rate_endpoint (eq : E = 0.24) (ha : 0 ≤ a P.P) : 𝕓 P.P = 0 := by
  rw [mixedRate,eq]
  exact fraction_endpoint _ _ _ ha

/-- A positive unlisted bill gives the two facts needed for the
retention tests before any comparison with the live split sums. -/
theorem open_data (h : 0 < Bill) : P ∉ (Listed).regions ∧ 0 < Residual P := by
  have hn := sub_pos.mp ((lt_max_iff.mp h).resolve_left (lt_irrefl _))
  have due := (mul_nonneg (show 0 ≤ (mu:ℝ) by norm_num [mu,rho])
    (childReturn_nn 𝕃 P.P)).trans_lt hn
  rw [gross_openBill] at due
  split at due
  · exact (lt_irrefl _ due).elim
  next off => exact ⟨off,due⟩

/-- In the scheduled comparison the boundary is impossible at a
removed member. The mass used by the gate is bounded by the actual
incoming support before clearing. -/
theorem strict_activation (ok : Laminar.HeadSite.Access.FinalCredit C 𝕃 m en)
    (ha : ∀ U ∈ (𝕃).removals, a U ∈ Set.Icc (0:ℝ) 1)
    (h : 0 < Bill) (rem : P.P ∈ (𝕃).removals) :
    E < 0.24 ∧ 3 * E ≤ 𝕀 P.P ∧ 𝕀 P.P ≤ Laminar.HeadSite.Access.support C 𝕃 𝕣 en P.P := by
  have due := (open_data hc hx C ht en m a P h).2
  obtain ⟨ub,lb,_⟩ := gross_removed_positive hc hx C ht en (𝕀) (𝕓) P due rem
  have nn := parent_excess_nn P hx
  have pos : 0 ≤ (Column.phi:ℝ) := by norm_num [Column.phi]
  refine ⟨ub.lt_of_ne ?_,by linarith only [lb,mul_nonneg pos nn],
    (enlarged_ok C 𝕃 en m ok _ rem).2.1⟩
  intro heq
  have hz := rate_endpoint hx C en m a P heq (ha _ rem).1
  have d := due.trans_le (gross_residual_le hc hx C ht en (𝕀) (𝕓) Listed P)
  rw [gross_perRegion,gross_freeDebt,ite_eq_left (.inr rem),zero_add,activeDebt] at d
  split at d
  · rw [hz,zero_mul] at d
    exact lt_irrefl _ d
  exact lt_irrefl _ d

local notation "Enabled" => enable hc hx C ht en (Reservations.Review.Initial.Access.LowWalls.gated hc hx C ht en m a)
local notation "Picked" => pick hc hx C ht en (Reservations.Review.Initial.Access.LowWalls.gated hc hx C ht en m a)

variable (other : RetRule (n+1)) (z : ℝ)
local notation "Rule" => HeadTripod.Witness.rule (T:=K₀) 𝕟 C 𝔼 hc ht 𝕣 Enabled other Picked
local notation "Keep" => procKeep x 𝕣 Rule z
local notation "Walls" => procWalls x 𝕣 Rule z

variable (ok : Laminar.HeadSite.Access.FinalCredit C (provided (ProjectionBound.band c x s hs) hx) m en)
    (ha : ∀ U ∈ (provided (ProjectionBound.band c x s hs) hx).removals, a U ∈ Set.Icc (0:ℝ) 1)
    (due : 0 < jointOpenBill hc hx C ht en m a P)
    (liveDebt : 0 < regionBalance hc hx C ht en m a P)
include ok ha due liveDebt

theorem gate (he : E ≤ (Column.y:ℝ)) :
    𝕣 ∉ P.P ∧ allowed hc hx C ht en (Reservations.Review.Initial.Access.LowWalls.gated hc hx C ht en m a) P := by
  have hr := (joint_positive_support hc hx C ht en m a P ok ha due).1
  have small := gross_force_small hc hx C ht en (𝕀) (𝕓) P
    (fun U hu => (mixed_ok C 𝕃 en m a ok ha U hu).1)
    (open_data hc hx C ht en m a P due).2 hr he
  refine ⟨hr,he.trans (by norm_num [Column.y]),.inl ?_,?_⟩
  · rcases small.1 with e|e <;> omega
  refine ⟨⟨P,rfl,.inl liveDebt⟩,?_⟩
  intro rem
  have t := strict_activation hc hx C ht en m a P ok ha due rem
  exact ⟨t.1,t.2.1⟩

/-- Every discarded positive regional balance in the low range needs a
strict deficit on some live split, even with the child return included. -/
theorem discarded_short (he : E ≤ (Column.y:ℝ)) (hd : ¬Keep P.P) :
    Short hc hx C ht en P Keep := by
  obtain ⟨hr,yes⟩ := gate hc hx C ht en m a P ok ha due liveDebt he
  obtain ⟨off,h⟩ := open_data hc hx C ht en m a P due
  have bad := HeadTripod.Witness.failure (T:=K₀) 𝕟 C 𝔼 hc ht 𝕣 P Enabled other Picked z hr hd
  by_contra full
  by_cases trigger : Overloaded hc hx C ht en P
  · exact bad (.inl ⟨⟨P,rfl,yes⟩,rule_one hc hx C ht en P Keep hr full trigger⟩)
  have no := unsplit hc hx C ht en P trigger
  have nn : ∀ U ∈ (𝕃).removals, 0 ≤ 𝕓 U := fun U hu =>
    (mixed_ok C 𝕃 en m a ok ha U hu).1
  have forced := gross_no_witness hc hx C ht en (𝕀) (𝕓) P nn h hr he off no
  have small := gross_force_small hc hx C ht en (𝕀) (𝕓) P nn h hr he
  obtain ⟨v,w,q,vw,large,adj,path,money,test⟩ := rule_three hc hx C ht en P Keep hr full forced
  obtain ⟨edge,ne⟩ := edgeGraph_adj.mp adj
  exact bad (.inr (.inr ⟨⟨P,rfl,v,q,edge,ne⟩,⟨yes,test,.inl (small.2 no).2,w,vw,large,path⟩,
    allCuts_pass hc hx C ht P Keep test money⟩))

/-- A removed cell with positive regional balance must be retained, at every
threshold. No separate endpoint assumption or witness is supplied. -/
theorem removed_kept (rem : P.P ∈ (𝕃).removals) : Keep P.P := by
  have lt := (strict_activation hc hx C ht en m a P ok ha due rem).1
  by_contra hd
  have short := discarded_short hc hx C ht en m a P other z ok ha due liveDebt
    (lt.le.trans (by norm_num [Column.y])) hd
  exact (short_row hc hx C ht en P Keep short).1 rem

theorem removed_special (rem : P.P ∈ (𝕃).removals)
    (init : ¬initKeep x 𝕣 (Retention.eta z) P.P) : P.P ∈ Walls :=
  mem_specialCells.mpr ⟨removed_kept hc hx C ht en m a P other z ok ha due liveDebt rem,init⟩

end Reservations.Review.Initial.Access.LowWalls
#print axioms Reservations.Review.Initial.Access.LowWalls.removed_special
