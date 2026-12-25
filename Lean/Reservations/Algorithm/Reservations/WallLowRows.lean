import Reservations.WallRetention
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
variable (P : (ProjectionBound.band c x s hs).Region)
local notation "D" => actual 𝕟 C 𝕃 hc ht (T:=K₀) en P
local notation "E" => Grid.excess x P.P
local notation "G" => edgeGraph (C.tree P)
local notation "J" => site_rowShare 𝕟 C 𝕃 hc ht (T:=K₀) 𝕣 P
local notation "F" => Child.distribution E
variable (K : Piece (n+1) → Prop)
local notation "𝕂" => aboveKeep K P.P
local notation "𝔸" => HeadTripod.active (T:=K₀) 𝕟 C 𝔼 hc ht 𝕣 K P

local notation "𝕀" => enlarged C 𝕃 en m
local notation "Bill" => jointOpenBill hc hx C ht en m a P
local notation "Enabled" => enable hc hx C ht en (Reservations.Review.Initial.Access.LowWalls.gated hc hx C ht en m a)
local notation "Picked" => pick hc hx C ht en (Reservations.Review.Initial.Access.LowWalls.gated hc hx C ht en m a)

variable (other : RetRule (n+1)) (z : ℝ)
local notation "Rule" => HeadTripod.Witness.rule (T:=K₀) 𝕟 C 𝔼 hc ht 𝕣 Enabled other Picked
local notation "Keep" => procKeep x 𝕣 Rule z
local notation "Walls" => procWalls x 𝕣 Rule z


/-- Only rows present before this split can enter either retention test.
The column capacities, pole set, fees and excess are unchanged. -/
def liveCell : HeadTripod.Cell (HeadTripod.Rows C) (Fin P.children.card) :=
  { D with
    live := (D).live.filter (· ∈ 𝔸)
    nonneg := fun i hi => (D).nonneg i (mem_filter.mp hi).1
    row := fun i hi => (D).row i (mem_filter.mp hi).1
    col := fun v hv => (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun i hi _ => (D).nonneg i hi v hv)).trans ((D).col v hv)
    keep_nn := fun i hi => (D).keep_nn i (mem_filter.mp hi).1
    keep := fun i hi => (D).keep i (mem_filter.mp hi).1 }

local notation "M" => liveCell hc hx C ht en P K
local notation "𝕋" => flexTotal 𝕟 C 𝕗 𝕣 𝕂 P.P P
local notation "𝕧" => HeadTripod.Witness.amount (T:=K₀) 𝕟 C 𝔼 hc ht 𝕣 𝕂 P

/-- The exact second loss on omitted rows. No first drop or total transit
mass is included here. -/
def absentSecond := ∑ i ∈ (D).live.filter (· ∉ 𝔸),
  ((∑ v ∈ (D).rem, (D).share i v) - (D).kept i)

theorem split_second :
    (M).loss + absentSecond hc hx C ht en P K = (D).loss :=
  sum_filter_add_sum_filter_not (D).live (fun i => i ∈ 𝔸)
    (fun i => (∑ v ∈ (D).rem, (D).share i v) - (D).kept i)

theorem live_split (p q : Fin P.children.card) : (M).splitMass G p q ≤ 𝕋 p q := by
  rw [HeadTripod.Cell.splitMass,← sum_filter]
  refine (sum_le_sum (fun i _ => mass_raw hc hx C ht en P i)).trans ?_
  change (∑ i ∈ (M).live.filter ((M).sees G p q), 𝕄 i.1 i.2 P.P) ≤
    ∑ i ∈ flexDirs 𝕟 C 𝕗 𝕣 𝕂 P.P P p q, 𝕄 i.1 i.2 P.P
  apply sum_le_sum_of_subset_of_nonneg
  · intro i hi
    obtain ⟨h,vis⟩ := mem_filter.mp hi
    exact seen_flex hc hx C ht en P K vis (mem_filter.mp h).2
  exact fun _ _ _ => shares_nn C 𝔼 hc ht 𝕣 _ _ _

/-- Both sides of a witness are measured by the same restricted matrix. -/
theorem live_amount {v w q : Fin P.children.card}
    (ne : v ≠ w) (large : (M).large = {v,w})
    (path : ((G).deleteEdges {s(v,q)}).Reachable q w) (A : Piece (n+1)) :
    2 * amount 𝕟 C 𝕃 hc ht (T:=K₀) 𝕣 P (M).live v w A ≤ 𝕧 v q A := by
  have hv := (M).large_sub (show v ∈ (M).large by simp [large])
  have hw := (M).large_sub (show w ∈ (M).large by simp [large])
  have sub : ({v,w} : Finset _) ⊆ (M).rem := insert_subset hv (singleton_subset_iff.mpr hw)
  let S := (sources 𝕟 C 𝕃 hc ht (T:=K₀) 𝕣 P (M).live v w).filter (fun i => source C i ⊆ A)
  have eq (i) : less 𝕟 C 𝕃 hc ht (T:=K₀) 𝕣 P v w i = min ((M).share i v) ((M).share i w) := by
    change _ = min ((D).share i v) ((D).share i w)
    rw [share_eq hc hx C ht en P,share_eq hc hx C ht en P]
    rfl
  rw [HeadTripod.Witness.amount_original,amount,mul_sum]
  refine le_trans (b := ∑ i ∈ S, 𝕄 i.1 i.2 P.P) (sum_le_sum ?_) ?_
  · intro i hi
    have row : i ∈ (M).live := (mem_filter.mp (mem_filter.mp hi).1).1
    have cap := (sum_le_sum_of_subset_of_nonneg (f := (M).share i) sub
      (fun _ hj _ => (M).nonneg i row _ hj)).trans
        (((M).row i row).trans (mass_raw hc hx C ht en P i))
    rw [sum_pair ne] at cap
    rw [eq]
    linarith only [cap,min_le_left ((M).share i v) ((M).share i w),
      min_le_right ((M).share i v) ((M).share i w)]
  change (∑ i ∈ S, 𝕄 i.1 i.2 P.P) ≤
    ∑ i ∈ (flexDirs 𝕟 C 𝕗 𝕣 𝕂 P.P P v q).filter (fun i => source C i ⊆ A), 𝕄 i.1 i.2 P.P
  apply sum_le_sum_of_subset_of_nonneg
  · intro i hi
    obtain ⟨src,atA⟩ := mem_filter.mp hi
    obtain ⟨row,pos⟩ := mem_filter.mp src
    rw [eq] at pos
    have hit := lt_min_iff.mp pos
    exact mem_filter.mpr ⟨seen_flex hc hx C ht en P K (p:=v) (q:=q) (r:=i)
      ⟨⟨v,hv,.refl _,hit.1⟩,⟨w,hw,path,hit.2⟩⟩ (mem_filter.mp row).2,atA⟩
  exact fun _ _ _ => shares_nn C 𝔼 hc ht 𝕣 _ _ _

variable (ok : Laminar.HeadSite.Access.FinalCredit C (provided (ProjectionBound.band c x s hs) hx) m en)
    (ha : ∀ U ∈ (provided (ProjectionBound.band c x s hs) hx).removals, a U ∈ Set.Icc (0:ℝ) 1)
    (due : 0 < jointOpenBill hc hx C ht en m a P)
    (liveDebt : 0 < regionBalance hc hx C ht en m a P)
include ok ha due liveDebt

local notation "𝕄₁" => liveCell hc hx C ht en P Keep
local notation "Fees" => HeadTripod.poleFee P
local notation "Cut" => headCoeff * (F * absentSecond hc hx C ht en P Keep)

theorem live_no_split (he : E ≤ (Column.y:ℝ)) (hd : ¬Keep P.P) :
    (𝕄₁).NoSplit G := by
  obtain ⟨hr,yes⟩ := gate hc hx C ht en m a P ok ha due liveDebt he
  have bad := HeadTripod.Witness.failure (T:=K₀) 𝕟 C 𝔼 hc ht 𝕣 P Enabled other Picked z hr hd
  have no := HeadTripod.observed_noSplit (T:=K₀) 𝕟 C 𝔼 hc ht 𝕣 Keep P hr
    (fun h => bad (.inl ⟨⟨P,rfl,yes⟩,h⟩))
  intro p q adj
  have le := no p q adj
  rw [HeadTripod.observed_flex,HeadTripod.observed_excess] at le
  refine (live_split hc hx C ht en P Keep p q).trans ?_
  change _ ≤ 1 + (D).e
  rw [actual_excess,Grid.excess,ite_eq_right (show P.P ≠ univ from fun e => hr (e ▸ mem_univ _))]
  exact le

theorem live_bill (he : E ≤ (Column.y:ℝ)) (hd : ¬Keep P.P) :
    Bill - Cut ≤ headCoeff * (F * ((𝕄₁).loss - (𝕄₁).extraDebit Fees) - parentRate E) := by
  have bound := bill_low hc hx C ht en m a P other z ok ha due liveDebt he hd
  rw [HeadTripod.Cell.lowNeed,actual_excess] at bound
  have pos := pos_of_mul_pos_right (due.trans_le bound) head_nn
  rw [max_eq_right ((lt_max_iff.mp pos).resolve_left (lt_irrefl _)).le,
      ← split_second hc hx C ht en P Keep] at bound
  change Bill - Cut ≤ headCoeff * (F * ((𝕄₁).loss - (D).extraDebit Fees) - parentRate E)
  linarith only [bound]

end Reservations.Review.Initial.Access.LowWalls
#print axioms Reservations.Review.Initial.Access.LowWalls.live_bill
#print axioms Reservations.Review.Initial.Access.LowWalls.live_no_split
#print axioms Reservations.Review.Initial.Access.LowWalls.live_amount
