import Reservations.WallMiddle
import Reservations.WallCommon
import Reservations.RegionalCreditBalance
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Positive high-region balances are initial or special walls.
This uses one rule for all thresholds, including the three-child case. -/
noncomputable section
namespace Reservations.Review.Initial.Access
open TSPGap RecursiveTSP RecursiveTSP.Pricing Assembly Finset Classical
  Column Grid Bands.Schedules Laminar Reservations.Directed
open Laminar.HeadSite.Access Laminar.HeadSite
set_option maxHeartbeats 3000000
set_option maxRecDepth 11000
variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
    {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
    (C : ChildTrees (ProjectionBound.band c x s hs))
    {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀)
local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx
local notation "𝕟" => Nat.succ_pos n
local notation "𝕣" => Fin.last n
variable (en : Piece (n+1) → Prop) (m a : Piece (n+1) → ℝ)
  (enable : RetRule (n+1)) (pick : (Piece (n+1) → Prop) → (P : (ProjectionBound.band c x s hs).Region) →
    Fin P.children.card → Fin P.children.card → Prop) (z : ℝ)
local notation "Rule" => HeadTripod.Witness.rule (T:=K₀) 𝕟 C (everyEdge 𝔇 hx) hc ht 𝕣 enable
  (pairOnCut (T:=K₀) 𝕟 C 𝕃 hc ht) pick
variable (P : (ProjectionBound.band c x s hs).Region)
local notation "E" => Grid.excess x P.P

theorem pending_high_kept (active : ruleTwoRange (T:=K₀) 𝕟 C 𝕃 hc ht P → ∀ K, enable K P.P)
    (hp : pendingRegion hc hx C ht en m a P) (high : 0.4 ≤ E) :
    procKeep x 𝕣 Rule z P.P := by
  obtain ⟨⟨⟨hr,hcases⟩,_⟩,walls,_⟩ := hp
  have wall := (walls.resolve_left high.not_gt).1
  have hy : (y:ℝ) < E := lt_of_lt_of_le (by norm_num [y]) high
  obtain ⟨hs,_,h⟩ := hcases.resolve_left (fun h => hy.not_ge h.1)
  have hu := (h.resolve_left (fun t => high.not_gt t.1)).2.1
  have on : ruleTwoRange (T:=K₀) 𝕟 C 𝕃 hc ht P := ⟨hr,hs,hy,hu,.inl high⟩
  exact tested_kept 𝕟 C 𝕃 hc ht enable pick z P (active on) on wall

theorem pending_high_special (active : ruleTwoRange (T:=K₀) 𝕟 C 𝕃 hc ht P → ∀ K, enable K P.P)
    (hp : pendingRegion hc hx C ht en m a P) (high : 0.4 ≤ E)
    (off : ¬initKeep x 𝕣 (Retention.eta z) P.P) : P.P ∈ procWalls x 𝕣 Rule z :=
  mem_specialCells.mpr ⟨pending_high_kept hc hx C ht en m a enable pick z P active hp high,off⟩

open HeadPole Laminar.HeadT1 LowWalls
open Exterior.Proposals Exterior.Exchange Exterior.Trees

theorem pending_initial (hp : pendingRegion hc hx C ht en m a P) (hz : 0 ≤ z)
    (h : initKeep x 𝕣 (Retention.eta z) P.P) : E ≤ Retention.eta z := by
  have hr := hp.1.1.1
  have ht : P.P ≠ univ := fun eq => hr (eq ▸ mem_univ _)
  rw [Grid.excess,ite_eq_right ht]
  rcases h with h|⟨v,h⟩|⟨_,h⟩
  · exact (ht h).elim
  · rw [h,hx.2.1 v,sub_self,Retention.threshold]
    exact div_nonneg hz (by norm_num)
  rw [cutSum_splitPoint_lift 𝕣 P.P hr] at h
  linarith only [h]

/-- Every high deficit is a special wall for the whole integration interval. -/
theorem pending_high_wall (active : ruleTwoRange (T:=K₀) 𝕟 C 𝕃 hc ht P → ∀ K, enable K P.P)
    (hp : pendingRegion hc hx C ht en m a P)
    (hz : z ∈ Set.Icc (0:ℝ) 1) (high : 0.4 ≤ E) :
    P.P ∈ procWalls x 𝕣 Rule z := by
  apply pending_high_special hc hx C ht en m a enable pick z P active hp high
  intro hi
  have he := pending_initial hc hx C ht en m a z P hp hz.1 hi
  rw [Retention.threshold] at he
  linarith only [high,he,hz.2]

local notation "𝔼" => everyEdge 𝔇 hx
local notation "𝕗" => portionAt (T:=K₀) C 𝔼 hc ht
local notation "𝕀" => enlarged C 𝕃 en m
local notation "Base" => pairOnCut (T:=K₀) 𝕟 C 𝕃 hc ht
local notation "Policy" => HeadTripod.Witness.rule (T:=K₀) 𝕟 C 𝔼 hc ht 𝕣
  (LowWalls.enable hc hx C ht en (Reservations.Review.Initial.Access.LowWalls.gated hc hx C ht en m a)) Base (LowWalls.pick hc hx C ht en (Reservations.Review.Initial.Access.LowWalls.gated hc hx C ht en m a))
local notation "D" => actual 𝕟 C 𝕃 hc ht (T:=K₀) en P
local notation "G" => edgeGraph (C.tree P)
local notation "Keep" => procKeep x 𝕣 Policy z
local notation "W" => procWalls x 𝕣 Policy z
local notation "Live" => flexTotal 𝕟 C 𝕗 𝕣 (aboveKeep Keep P.P) P.P P
local notation "Flow" => HeadTripod.Witness.amount (T:=K₀) 𝕟 C 𝔼 hc ht 𝕣 (aboveKeep Keep P.P) P
local notation "τ" => transit hc hx C ht en P Keep univ
local notation "credit" => fundedAt hc hx C ht en m a P
local notation "debt" => regionBalance hc hx C ht en m a P

local notation "Billed" => jointOpenBill hc hx C ht en m a P
local notation "cell" => site_lossCell 𝕟 C 𝕃 hc ht (T:=K₀) 𝕣 P
local notation "amounts" => mixedRate C 𝕃 en m a
local notation "records" => gross_selectedList hc hx C ht en (𝕀) (amounts)


theorem active_pair (pos : 0 < debt) (on : ruleTwoRange (T:=K₀) 𝕟 C 𝕃 hc ht P) (K) :
    LowWalls.enable hc hx C ht en (LowWalls.gated hc hx C ht en m a) K P.P := by
  obtain ⟨_,hm,_,top,large⟩ := on
  refine ⟨P,rfl,top.le,?_,⟨P,rfl,.inl pos⟩,fun h => (hm h).elim⟩
  rcases large with high|three
  · exact .inr high
  left
  rw [actual,ite_eq_right hm]
  omega

def middleTriple : Prop :=
  (Column.y:ℝ) < E ∧ E < 0.4 ∧ (cell).large.card ≠ 2

theorem middle_due (hr : 𝕣 ∉ P.P) (hm : P.P ∉ (𝕃).removals) (pos : 0 < debt) :
    stillOwes 𝕟 C 𝕃 hc ht (T:=K₀) P := by
  have owing := sub_pos.mp (pos.trans_le (regionBalance_le hc hx C ht en m a P))
  have due : 0 < Billed := pos_of_mul_pos_right
    ((fundedAt_nonneg hc hx C ht en m a P).trans_lt owing) ((𝔇).positive P.level).le
  have hn := sub_pos.mp ((lt_max_iff.mp due).resolve_left (lt_irrefl _))
  rw [gross_openBill,ite_eq_right (open_data hc hx C ht en m a P due).1] at hn
  have b := hn.trans_le (gross_residual_le hc hx C ht en (𝕀) (amounts) (records) P)
  rw [gross_perRegion,activeDebt,ite_eq_right (fun h => hm h.1),
    add_zero,gross_freeDebt,ite_eq_right (not_or_intro hr hm)] at b
  exact b

theorem middle_kept (active : ruleTwoRange (T:=K₀) 𝕟 C 𝕃 hc ht P → ∀ K, enable K P.P)
    (hp : pendingRegion hc hx C ht en m a P) (pos : 0 < debt)
    (kind : middleTriple hc hx C ht P) :
    incomingOuter (𝔇) P.P ≤ 1 ∧ procKeep x 𝕣 Rule z P.P := by
  obtain ⟨large,small,notTwo⟩ := kind
  have hr := hp.1.1.1
  have hm := (hp.1.1.2.resolve_left (fun h => large.not_ge h.1)).1
  have owing := middle_due hc hx C ht en m a P hr hm pos
  obtain ⟨k,le,wall⟩ := (middle_pair_or_wall 𝕟 C 𝕃 hc ht P hr hm large small owing).resolve_left notTwo
  have on : ruleTwoRange (T:=K₀) 𝕟 C 𝕃 hc ht P := ⟨hr,hm,large,small.trans (by norm_num),.inr k⟩
  exact ⟨le,tested_kept 𝕟 C 𝕃 hc ht enable pick z P (active on) on wall⟩

/-- Unpaid cells are classified for the same rule and the same threshold.
A discarded low cell has to pay only for missing transit, unless the live
directions exhibit an admissible cut with an actual shortfall. -/
def screenedAt : Prop :=
  E ≤ Retention.eta z ∨ P.P ∈ W ∨
    (E < 0.4 ∧ P.P ∉ (𝕃).removals ∧
      (((Column.y:ℝ) < E ∧ (cell).large.card = 2) ∨
        (0 < τ ∧ τ ≤ incomingOuter (𝔇) P.P ∧
          (debt + credit ≤ P.price * (headCoeff * (Child.distribution E * (τ / 2))) ∨
            (E < 0.093 ∧ ∃ v w q I, v ≠ w ∧ (D).large = {v,w} ∧ (G).Adj v q ∧
              ((G).deleteEdges {s(v,q)}).Reachable q w ∧ 3 * E < Live v q ∧
              HeadTripod.Witness.admissible (d:=𝔇) 𝕟 𝕣 (fun _ => False) P.P I ∧
              HeadTripod.Witness.shortfall (x:=x) P.P (Flow v q) I ∧
              HeadTripod.Witness.deficient (x:=x) P.P (Flow v q) I)))))

def screenedRegion : Prop :=
  pendingRegion hc hx C ht en m a P ∧
    ∀ t ∈ Set.Icc (0:ℝ) 1, screenedAt hc hx C ht en m a t P

theorem positive_screened (ok : Laminar.HeadSite.Access.FinalCredit C 𝕃 m en)
    (ha : ∀ U ∈ (provided (ProjectionBound.band c x s hs) hx).removals, a U ∈ Set.Icc (0:ℝ) 1)
    (pos : 0 < debt) :
    screenedRegion hc hx C ht en m a P := by
  have hp := positive_balance hc hx C ht en m a P ok ha pos
  refine ⟨hp,?_⟩
  intro z hz
  by_cases hi : initKeep x 𝕣 (Retention.eta z) P.P
  · exact .inl (pending_initial hc hx C ht en m a z P hp hz.1 hi)
  refine Or.inr (or_iff_not_imp_left.mpr fun off => ?_)
  have drop : ¬ procKeep x 𝕣 Policy z P.P :=
    fun h => off (mem_specialCells.mpr ⟨h,hi⟩)
  have he : E < 0.4 := lt_of_not_ge fun high =>
    drop (pending_high_kept hc hx C ht en m a _ _ z P (active_pair hc hx C ht en m a P pos) hp high)
  refine ⟨he,?_⟩
  rcases lt_or_ge (Column.y:ℝ) E with large|small
  · refine ⟨(hp.1.1.2.resolve_left (fun h => large.not_ge h.1)).1,.inl ⟨large,?_⟩⟩
    by_contra ne
    have keep := middle_kept hc hx C ht en m a
      (LowWalls.enable hc hx C ht en (Reservations.Review.Initial.Access.LowWalls.gated hc hx C ht en m a)) (LowWalls.pick hc hx C ht en (Reservations.Review.Initial.Access.LowWalls.gated hc hx C ht en m a)) z P (active_pair hc hx C ht en m a P pos) hp pos ⟨large,he,ne⟩
    exact drop keep.2
  have h := regionBalance_le hc hx C ht en m a P
  have owing := sub_pos.mp (pos.trans_le h)
  have due := pos_of_mul_pos_right ((fundedAt_nonneg hc hx C ht en m a P).trans_lt owing)
    ((𝔇).positive P.level).le
  obtain ⟨nr,nn,cap⟩ := discarded hc hx C ht en m a P Base z ok ha due pos small drop
  refine ⟨nr,.inr ⟨nn,cap,?_⟩⟩
  rcases paid_or_witness hc hx C ht en m a P Base z ok ha due pos small drop with paid|bad
  · exact .inl ((le_sub_iff_add_le.mp h).trans
      (mul_le_mul_of_nonneg_left paid ((𝔇).positive P.level).le))
  exact .inr bad.2

end Reservations.Review.Initial.Access
#print axioms Reservations.Review.Initial.Access.pending_high_wall
#print axioms Reservations.Review.Initial.Access.positive_screened
