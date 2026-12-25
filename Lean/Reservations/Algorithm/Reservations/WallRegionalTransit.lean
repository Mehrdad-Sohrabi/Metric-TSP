import Reservations.WallRegionalCost
import Reservations.ProposalNextRowBudget
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Continuing directions at a retained cell have opposite sides
outside the original parent. The full set is subject to a single
exterior capacity, with the same discard factor as the local loss. -/
noncomputable section
namespace Reservations.Laminar.HeadSite.Access
open Finset TSPGap RecursiveTSP Bands Grid HeadTripod HeadT1 HeadPole
open scoped Classical
set_option maxHeartbeats 1700000
set_option maxRecDepth 9800
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {T K₀ : Finset (Label (n+1))} (hn : 0 < n+1) (C : ChildTrees d)
  (L : d.Schedules hx) (hc : IsMetric c) (ht : IsKruskal (-c) K₀)
  (en stop : Piece (n+1) → Prop) (rule : RetRule (n+1)) (z : ℝ)
local notation "root" => Fin.last n
local notation "sched" => everyEdge d hx
local notation "K" => procKeep x (root) rule z
local notation "M" => shares C (sched) hc ht (T:=T) (root)
local notation "W" => siteWeights C L hc ht (T:=T) (root)
local notation "takeAt" => terminalShare hn C (hx:=hx) hc ht (T:=T) (root) rule z
local notation "gain" => rowGain hn C L hc ht (T:=T) (root) en stop rule z
local notation "usedAt" => spent hn C L hc ht (T:=T) (root)
local notation "castPd" => Fin.castAdd (Finset.card (zeroEdges c T))

variable (P : d.Region)
local notation "activeCell" => actual hn C L hc ht (T:=T) en P
local notation "J" => site_rowShare hn C L hc ht (T:=T) (root) P
local notation "κ" => site_rowTake hn C L hc ht (T:=T) (root) P
local notation "F" => Child.distribution (Grid.excess x P.P)
local notation "sp" => arrival hc d.u P.P
local notation "liveRows" => HeadTripod.remaining L P

local notation "flow" => localTransit hn C L hc ht (T:=T) en P
local notation "credit" => directCredit hn C L hc ht (T:=T) en stop rule z P
local notation "outer" => incomingOuter d P.P

theorem continuing_source {B : d.Region} (hp : P.P ∈ B.children)
    {r : HeadTripod.Rows C} (nd : destination C r ≠ P.P) (pos : 0 < J r P.P / F) :
    source C r ⊆ B.Pᶜ := by
  obtain ⟨i,_,hit⟩ := reached_of_positive hn C L hc ht (root) P r P.P pos
  have sub := cellOf_sub hn C (W) r.1 r.2 i
  rw [hit] at sub
  have lt : P.P ⊂ destination C r := Finset.ssubset_iff_subset_ne.mpr ⟨sub,Ne.symm nd⟩
  intro u hu
  apply mem_compl.mpr
  intro hB
  obtain ⟨V,hV,uv⟩ := B.children_cover hB
  have sv := above_child d hn B hp hV (sideOf_mem hn (adjOf C r.1) r.2) lt
  exact disjoint_left.mp (sideOf_disjoint (adjOf C r.1) r.2) (sv uv) hu

theorem localTransit_le (hr : (root) ∉ P.P) : flow ≤ F * outer := by
  obtain ⟨B,hB⟩ := parent_region P hc hr
  unfold localTransit
  rcases (F_nn (parent_excess_nn P hx)).eq_or_lt with hf|hf
  · rw [← hf,zero_mul]
    refine sum_nonpos fun r _ => ?_
    split
    · exact le_rfl
    unfold site_rowShare site_visitRow
    split
    · exact le_rfl
    rename_i hcl
    have h := visit_direction hn C (sched) hc ht (T:=T) (W) (root) P P.P r.1 r.2 hcl
    simpa only [← hf,mul_zero,ite_self] using h
  rw [mul_comm]
  apply (div_le_iff₀ hf).mp
  let Y := (activeCell).live.filter fun r => destination C r ≠ P.P ∧ 0 < J r P.P / F
  refine le_trans (b:=∑ r ∈ Y, J r P.P / F) ?_ ?_
  · unfold Y
    rw [sum_div,sum_filter]
    refine sum_le_sum fun r _ => ?_
    by_cases dir : destination C r = P.P
    · simp [dir]
    rw [if_neg dir]
    split
    · exact le_rfl
    rename_i off
    exact le_of_not_gt fun pos => off ⟨dir,pos⟩
  rw [incomingOuter_eq hB]
  refine rows_capacity hn C L hc ht (T:=T) (root) P ?_ (fun r h => (mem_filter.mp h).2.2) ?_
  · exact disjoint_left.mpr fun _ hu hv =>
      (mem_compl.mp hv) ((B.mem_children.mp hB).2 hu)
  intro r h
  exact continuing_source hn C L hc ht (T:=T) P hB (mem_filter.mp h).2.1 (mem_filter.mp h).2.2

def regionalTransit := if P.P ∈ L.removals then 0 else outer

local notation "beta" => regionalTransit L P

theorem regional_bound (hr : (root) ∉ P.P) :
    sp * (F * ((activeCell).loss - beta)) ≤ originalLoss hn C L hc ht (T:=T) P := by
  refine le_trans ?_ (original_bound hn C L hc ht (T:=T) en P hr)
  apply mul_le_mul_of_nonneg_left _ (ChainWalls.base_nn hc (root) P hr)
  rw [mul_sub]
  refine sub_le_sub le_rfl ?_
  unfold regionalTransit
  split
  · rename_i rem
    rw [localTransit_removed hn C L hc ht (T:=T) en P rem,mul_zero]
  exact localTransit_le hn C L hc ht (T:=T) en P hr

theorem held_margin (hr : (root) ∉ P.P) (kept : K P.P) :
    sp * (F * ((activeCell).loss - beta)) ≤ credit :=
  (regional_bound hn C L hc ht (T:=T) en P hr).trans
    (original_paid hn C L hc ht (T:=T) en stop rule z P kept)

end Reservations.Laminar.HeadSite.Access
#print axioms Reservations.Laminar.HeadSite.Access.held_margin
