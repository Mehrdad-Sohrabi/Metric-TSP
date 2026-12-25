import Reservations.CloudJointIntegral
import Reservations.CloudJointGeometry
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Apply the subtour comparison to every packed selection. The only
site costs still positive come from pairs with distinct early pieces
on both sides. The full wall and exterior rebates remain available. -/
noncomputable section
namespace Reservations.Manuscript.Sparse.Shore
open RecursiveTSP.Price RecursiveTSP.Pricing Paths.Graphic
open TSPGap RecursiveTSP Assembly Review Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed Exterior.CertKernel
open Discount.Cutoff Spokes
set_option maxHeartbeats 370000
set_option maxRecDepth 10800

section Quotes
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {L : d.Schedules hx} {T K : Labels (n+1)}
    (W : Realized L T) (hc : IsMetric c) (rx : RationalData x)
    (full : ∀ R, (L.localPlan R).Full) (hT : Bands.Greedy L.priorityKey T)
    (hn : 2 ≤ n) (unit : lpCost c x = 1) (ht : IsKruskal (-c) K)

set_option maxHeartbeats 3000000 in
include full hT in
theorem room_nonneg {pay : Fin L.m → ℝ} (pr : Prices W pay) {saving : ℝ}
    (shift : let g := metricData (by omega) hc hx unit ht
      0 ≤ shiftRoom (g.H d.u) (g.D d.u) (g.residual d.u))
    (low : uniform < tourOpt c)
    (external : L.mixedScore (HeadT1.bestSplit L) + saving/(extCost:ℝ) + (Column.precision:ℝ) ≤
        3/2-tourOpt c + (Column.precision:ℝ) + (Collection.extMultiplier:ℝ)*missingMass c x d.u) :
    0 ≤ extraRoom W hc rx hn unit ht saving + 18.55 * (Early.Concentration.credit L - Shore.credit L pay) := by
  let g := metricData (by omega) hc hx unit ht
  have pos : 0 < (extCost:ℝ) := by exact_mod_cast (by decide +kernel : (0:ℚ) < extCost)
  have h : saving ≤ exteriorCredit L uniform := by
    rw [exteriorCredit,←div_le_iff₀ pos,exteriorBase]
    linarith only [external,low]
  have positive : totalScore W hc (g.H d.u) ≤ 3/2+g.D d.u-uniform := by
    linarith only [total_score_le W (by omega) hc unit ht,low]
  have connector : (baseline W (g.H d.u)).full + (priceSlack W + W.bonus + tourRoom W) ≤
      3/2+g.D d.u-uniform := (tourRoom_eq W hc hT hn unit ht).le.trans (sub_le_sub_left low.le _)
  have spokes := tourOpt_le hc (focused_tour W hc rx full hT pr (by omega) unit ht)
  have room := shared_after_spokes W hc (g.H d.u) (g.D d.u) uniform
    (offer:=tourRoom W) (earnings:=earnings rx W + 18.55 * Shore.credit L pay)
    (child:=Reservations.Directed.childRoom hc L) positive connector
  have paid := room (by
    rw [show earnings rx W + 18.55 * Shore.credit L pay -
        (18.55 * (priceSlack W - L.joint hc) + Reservations.Directed.childRoom hc L) =
      earnings rx W - (18.55 * (priceSlack W - L.joint hc - Shore.credit L pay) +
        Reservations.Directed.childRoom hc L) by ring]
    linarith only [spokes,low])
  unfold extraRoom postSpokeRoom
  dsimp only at shift ⊢
  dsimp only [g] at paid
  linarith only [shift,h,paid]

end Quotes

variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)}
  {W : Realized L T} {pay : Fin L.m → ℝ} {i : Fin L.m}
  {rx : RationalData x} {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ}
  {t l w : Fin L.m → ℝ} {far : Fin L.m → ℝ}
  {H : (fundedRequests L p q t l w).Selection}

def fragmented (L : d.Schedules hx) (pay : Fin L.m → ℝ) (A : Finset (Fin L.m)) :=
  (A.filter fun i => 0 < pay i ∧ ¬Focused L i).filter fun i => ¬plainSplit L i

set_option maxHeartbeats 1600000 in
theorem remaining (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (full : ∀ R, (L.localPlan R).Full) (hn : 2 ≤ n) (unit : lpCost c x = 1)
    (P : Prices W pay) (A : Finset (Fin L.m)) :
    (∑ i ∈ A.filter (pendingSite W), max 0 (pay i)) ≤
      (∑ i ∈ A, paidAt L pay i) + (∑ i ∈ fragmented L pay A, pay i) + 5.70 * tourRoom W := by
  let B := A.filter fun i => 0 < pay i ∧ ¬Focused L i
  let M := B.filter (plainSplit L)
  have dis (i) (hi : i ∈ M) : 0 < pay i ∧ ¬Focused L i :=
    (mem_filter.mp (mem_filter.mp hi).1).2
  have off : ∀ i ∈ M, ¬Orient.possible L i := fun i hi ready =>
    (dis _ hi).2 (focus_of_orientation hc hT P (dis _ hi).1 ready)
  have obs : ∀ i ∈ M, Marker.Trace L i 0.025 := by
    intro i hi
    exact Classical.choice ((mem_filter.mp hi).2.resolve_left (fun h => off i hi h.2))
  have late := Marker.exclusive_budget hc hT full hn unit
    (fun i hi => P.tight i (dis _ hi).1) obs off (fun i hi => (dis _ hi).1.le)
  have eq : (∑ i ∈ A.filter (pendingSite W), max 0 (pay i)) =
      (∑ i ∈ A, paidAt L pay i) + ∑ i ∈ B, pay i := by
    unfold B
    rw [sum_filter,sum_filter,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases pos : 0 < pay i
    · by_cases focus : Focused L i <;>
        simp [paidAt,pos,P.pending i pos,focus,max_eq_right pos.le]
    simp [paidAt,pos,max_eq_left (not_lt.mp pos)]
  have split : (∑ i ∈ M, pay i) + (∑ i ∈ fragmented L pay A, pay i) = ∑ i ∈ B, pay i :=
    sum_filter_add_sum_filter_not B (plainSplit L) pay
  linarith only [split,eq,late]

def Shortage (W : Realized L T) (hc : IsMetric c) (rx : RationalData x)
    (full : ∀ R, (L.localPlan R).Full)
    (H : (fundedRequests L p q t l w).Selection) (far : Fin L.m → ℝ)
    (extra : ℝ) (pay : Fin L.m → ℝ) (regional : ℝ) : Prop :=
  ∀ S r, Packed W rx H far full S r →
    extra + postSpokeRoom W hc + (16.15*tourRoom W - r*offerGain W) +
      (∑ i ∈ S, 18.55 * Early.funds L i) + (∑ i ∈ S, paidAt L pay i) +
      (∑ i ∈ S, sideReceipt L i) +
      firstReturns hc d (HeadSite.childReturn L) + (poleCost:ℝ)*precision +
      (∑ i ∈ Sᶜ, max 0 (-pay i)) <
    (∑ i ∈ fragmented L pay Sᶜ, pay i) + regional

set_option maxHeartbeats 1700000 in
theorem shortage (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (full : ∀ R, (L.localPlan R).Full) (hn : 2 ≤ n) (unit : lpCost c x = 1)
    {extra regional : ℝ} (P : Prices W pay)
    (bad : UnfundedSites W hc rx full H far extra pay regional) :
    Shortage W hc rx full H far
      (extra + 18.55 * (Early.Concentration.credit L - Shore.credit L pay)) pay regional := by
  intro S r pack
  have h := bad S r pack
  rw [remainingSites] at h
  have hi := h.trans_le (add_le_add (min_le_left ..) le_rfl)
  linarith only [hi,credit_eq L pay,sum_add_sum_compl S (paidAt L pay),
    remaining hc hT full hn unit P Sᶜ]

theorem uncovered {hc : IsMetric c} {full : ∀ R, (L.localPlan R).Full}
    {extra regional : ℝ} (bad : Shortage W hc rx full H far extra pay regional) :
    extra + postSpokeRoom W hc + 16.15*tourRoom W +
      firstReturns hc d (HeadSite.childReturn L) + (poleCost:ℝ)*precision +
      (∑ i, max 0 (-pay i)) <
    (∑ i ∈ fragmented L pay univ, pay i) + regional := by
  simpa only [zero_mul,sub_zero,sum_empty,add_zero,compl_empty] using bad ∅ 0 .empty

theorem obstruction (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (full : ∀ R, (L.localPlan R).Full) (P : Prices W pay)
    {A : Finset (Fin L.m)} (hi : i ∈ fragmented L pay A)
    (X : L.Anchor i (L.U i) (anchorMass L i)) (Y : L.Anchor i (L.V i) (anchorMass L i)) :
    (Nested L i ∨ Separated L i) ∧ Bypass.Third L i (Early.base L i) X.A Y.A := by
  obtain ⟨h,off⟩ := mem_filter.mp hi
  obtain ⟨_,pos,no⟩ := mem_filter.mp h
  have far := (P.pending i pos).2.2.1
  refine ⟨geometry_of_pos hT full P pos off,?_⟩
  by_contra ht
  apply no
  rcases Bypass.two_pieces X Y far (full _) (Early.base_band L i) ht with left|right
  · exact focus_of_own hc hT P pos (mem_insert_self ..) X left
  exact focus_of_own hc hT P pos (mem_insert_of_mem (mem_singleton_self _)) Y right

end Reservations.Manuscript.Sparse.Shore
#print axioms Reservations.Manuscript.Sparse.Shore.room_nonneg
#print axioms Reservations.Manuscript.Sparse.Shore.shortage
#print axioms Reservations.Manuscript.Sparse.Shore.obstruction
