import Reservations.WallLowBonus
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

/-- If two chains under different retentions end at the same node, the
retention available from the higher start also permits the lower chain.
The two chains need not have the same masses or tie choices. -/
theorem visit_again {n : ℕ} {L : Family n} {K K' : Piece n → Prop}
    (single : ∀ v, K {v}) (single' : ∀ v, K' {v}) {p q : L.Node}
    {f g : Piece n → ℝ} (below : p ≤ q) (same : L.chain K f p = L.chain K' g q) :
    L.chain K' f p = L.chain K f p := by
  have agree (r : L.Node) (lo : L.chain K f p ≤ r) (hi : r ≤ p) :
      K r.val ↔ K' r.val := by
    rcases lo.eq_or_lt with eq|lt
    · subst r
      have h := Family.chain_keep (w:=f) single p
      have h' := Family.chain_keep (w:=g) single' q
      rw [← same] at h'
      exact iff_of_true h h'
    have h := Family.chain_between (w:=f) single p r lt hi
    rw [same] at lt
    exact iff_of_false h (Family.chain_between (w:=g) single' q r lt (hi.trans below))
  have seq (i : ℕ) (hi : i ≤ p.val.card) :
      L.chainSeq K' f p i = L.chainSeq K f p i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Family.chainSeq_succ,Family.chainSeq_succ,ih (by omega)]
      exact (Family.chainNext_congr_keep (agree _ (Family.chainSeq_anti single p (by omega))
        (Family.chainSeq_le single p i))).symm
  exact seq _ le_rfl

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


local notation "𝕄" => shares C 𝔼 hc ht (T:=K₀) 𝕣
variable (other : RetRule (n+1))
local notation "Rule" => HeadTripod.Witness.rule (T:=K₀) 𝕟 C 𝔼 hc ht 𝕣 Enabled other Picked
local notation "Keep" => procKeep x 𝕣 Rule
local notation "Active" => HeadTripod.active (T:=K₀) 𝕟 C 𝔼 hc ht 𝕣
local notation "Cut" => absentSecond hc hx C ht en P
local notation "Return" => fun z => Bill - headCoeff * (F * Cut (Keep z))


local notation "Fam" => ofBands 𝔇 𝕟
local notation "Seen" => fun z => Active (Keep z) P
local notation "Src" => fun i : HeadTripod.Rows C => sideNode 𝕟 (paidAdj C (Prod.fst i)) (Prod.snd i)

/-- Among two starting cells the larger one sees at least as many walls.
Hence any direction reaching P from there certifies passage for every
shorter direction that can reach P at any threshold. -/
theorem lower_visible {z z' : ℝ} {i j : HeadTripod.Rows C}
    (visible : i ∈ (Seen) z) (top : j ∈ (Seen) z')
    (len : ((Src) i).val.card ≤ ((Src) j).val.card) : i ∈ (Seen) z' := by
  have hi : P.P ⊆ ((Src) i).val := HeadTripod.active_sub (T:=K₀) 𝕟 C 𝔼 hc ht 𝕣 (Keep z) P visible
  have hj : P.P ⊆ ((Src) j).val := HeadTripod.active_sub (T:=K₀) 𝕟 C 𝔼 hc ht 𝕣 (Keep z') P top
  have le : (Src) i ≤ (Src) j := by
    rcases (Fam).laminar _ ((Src) i).2 _ ((Src) j).2 with h|h|h
    · exact h
    · exact (eq_of_subset_of_card_le h len).symm.le
    obtain ⟨v,hv⟩ := P.upper.nonempty
    exact (disjoint_left.mp h (hi hv) (hj hv)).elim
  have same : (Fam).chain (aboveKeep (Keep z) P.P) (guide 𝔇 (𝕄 i.1 i.2)) ((Src) i) =
      (Fam).chain (aboveKeep (Keep z') P.P) (guide 𝔇 (𝕄 j.1 j.2)) ((Src) j) :=
    Subtype.ext ((mem_filter.mp visible).2.trans (mem_filter.mp top).2.symm)
  have eq := visit_again (aboveKeep_single (Keep z) P.P)
    (aboveKeep_single (Keep z') P.P) le same
  exact mem_filter.mpr ⟨mem_univ _,(congrArg Subtype.val eq).trans (mem_filter.mp visible).2⟩

def sometimesActive := univ.filter fun i : HeadTripod.Rows C =>
  ∃ z : ℝ, ¬ Keep z P.P ∧ i ∈ (Seen) z

local notation "Ever" => sometimesActive hc hx C ht en m a P other

theorem all_visible {z : ℝ} (hd : ¬ Keep z P.P) : ∃ t, ¬ Keep t P.P ∧ (Seen) t = Ever := by
  have sub (t) (ht : ¬ Keep t P.P) : (Seen) t ⊆ Ever :=
    fun i hi => mem_filter.mpr ⟨mem_univ _,t,ht,hi⟩
  by_cases ne : (Ever).Nonempty
  · obtain ⟨j,hj,maxj⟩ := (Ever).exists_max_image (fun r => ((Src) r).val.card) ne
    obtain ⟨t,dt,top⟩ := (mem_filter.mp hj).2
    refine ⟨t,dt,Subset.antisymm (sub t dt) ?_⟩
    intro i hi
    obtain ⟨w,_,vis⟩ := (mem_filter.mp hi).2
    exact lower_visible hc hx C ht en m a P other vis top (maxj i hi)
  exact ⟨z,hd,Subset.antisymm (sub z hd) (fun i hi => (ne ⟨i,hi⟩).elim)⟩

def neverSecond := ∑ i ∈ (D).live.filter (· ∉ Ever),
  ((∑ v ∈ (D).rem, (D).share i v) - (D).kept i)

/-- No direction that reaches a discarded P even once is charged as
absent. The surviving deduction is independent of the cutoff at P. -/
theorem permanent_bound (due : 0 < Bill) (liveDebt : 0 < regionBalance hc hx C ht en m a P) (he : E ≤ (Column.y:ℝ))
    {z : ℝ} (hd : ¬ Keep z P.P) :
    Bill - thresholdBonus hc hx C ht en m a P other ≤
      headCoeff * (F * neverSecond hc hx C ht en m a P other) := by
  obtain ⟨w,drop,eq⟩ := all_visible hc hx C ht en m a P other hd
  have paid := thresholdBonus_lower hc hx C ht en m a P other due liveDebt he drop
  have loss : Cut (Keep w) = neverSecond hc hx C ht en m a P other := by
    unfold absentSecond neverSecond
    change Active (Keep w) P = Ever at eq
    rw [eq]
  change Bill - headCoeff * (F * Cut (Keep w)) ≤ thresholdBonus hc hx C ht en m a P other at paid
  rw [loss] at paid
  linarith only [paid]

end Reservations.Review.Initial.Access.LowWalls
#print axioms Reservations.Review.Initial.Access.LowWalls.permanent_bound
