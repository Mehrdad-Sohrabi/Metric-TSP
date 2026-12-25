import Reservations.WallMissing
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
local notation "𝕆" => HeadTripod.observed (T:=K₀) 𝕟 C 𝔼 hc ht 𝕣 K P
local notation "𝕋" => flexTotal 𝕟 C 𝕗 𝕣 𝕂 P.P P
local notation "𝕧" => HeadTripod.Witness.amount (T:=K₀) 𝕟 C 𝔼 hc ht 𝕣 𝕂 P
local notation "𝔹₀" => flexAmount 𝕟 C 𝕃 hc ht (T:=K₀) en P

variable {p q : Fin P.children.card} {r : HeadTripod.Rows C}
local notation "𝕦" => omitted hc hx C ht en P K
/-- Bound all absent rows using one set of directions, independently of
which child-tree split is being tested. The term can be restricted to
the source side of an actual witness. -/
def missingRows (A : Piece (n+1)) :=
  (D).live.filter (fun i => 0 < J i P.P / F ∧ source C i ⊆ A ∧ i ∉ 𝔸)

local notation "𝕊" => missingRows hc hx C ht en P K

def transit (A : Piece (n+1)) : ℝ := ∑ i ∈ 𝕊 A, J i P.P / F

theorem omitted_le_transit (p q : Fin P.children.card) (A : Piece (n+1)) :
    𝕦 p q A ≤ transit hc hx C ht en P K A := by
  unfold omitted transit
  rw [← sum_filter]
  refine (sum_le_sum (fun i _ => mass_le hc hx C ht en P i)).trans ?_
  apply sum_le_sum_of_subset_of_nonneg
  · intro i hi
    obtain ⟨live,vis,src,miss⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨live,seen_positive hc hx C ht en P live vis,src,miss⟩
  exact fun i h _ => (mem_filter.mp h).2.1.le

/-- A continuing row comes from outside the original parent B. -/
theorem source_above {B : (𝔇).Region} (hp : P.P ∈ B.children)
    {A : Piece (n+1)} (hi : r ∈ 𝕊 A) : source C r ⊆ B.Pᶜ := by
  obtain ⟨_,pos,_,miss⟩ := mem_filter.mp hi
  have nd : P.P ≠ destination C r := fun e =>
    miss (direct_active (T:=K₀) (hx:=hx) 𝕟 C hc ht 𝕣 P K r e.symm)
  obtain ⟨i,_,hit⟩ := reached_of_positive 𝕟 C 𝕃 hc ht 𝕣 P r P.P pos
  have sub := cellOf_sub 𝕟 C (siteWeights C 𝕃 hc ht (T:=K₀) 𝕣) r.1 r.2 i
  rw [hit] at sub
  have lt : P.P ⊂ destination C r := Finset.ssubset_iff_subset_ne.mpr ⟨sub,nd⟩
  intro u hu
  apply mem_compl.mpr
  intro hB
  obtain ⟨V,hV,uv⟩ := B.children_cover hB
  have sv := above_child 𝔇 𝕟 B hp hV (sideOf_mem 𝕟 (adjOf C r.1) r.2) lt
  exact disjoint_left.mp (sideOf_disjoint (adjOf C r.1) r.2) (sv uv) hu

/-- The b⁺ bound from §8, simultaneously for the normalized rows missing
at this threshold. No per-edge addition of the same allowance is needed. -/
theorem transit_le {B : (𝔇).Region} (hp : P.P ∈ B.children) (A : Piece (n+1)) :
    transit hc hx C ht en P K A ≤ pairSum x P.P (A ∩ B.Pᶜ) := by
  unfold transit
  apply rows_capacity 𝕟 C 𝕃 hc ht (T:=K₀) 𝕣 P
  · exact disjoint_left.mpr fun _ hu hv =>
      (mem_compl.mp (mem_inter.mp hv).2) ((B.mem_children.mp hp).2 hu)
  · exact fun _ hi => (mem_filter.mp hi).2.1
  intro i hi
  intro v hv
  exact mem_inter.mpr ⟨(mem_filter.mp hi).2.2.1 hv, source_above hc hx C ht en P K hp hi hv⟩

theorem live_deficit_le {B : (𝔇).Region} (hp : P.P ∈ B.children)
    (p q : Fin P.children.card) (A : Piece (n+1)) :
    𝔹₀ p q A - 𝕧 p q A ≤ pairSum x P.P (A ∩ B.Pᶜ) := by
  apply le_trans _ ((omitted_le_transit hc hx C ht en P K p q A).trans
    (transit_le hc hx C ht en P K hp A))
  linarith only [amount_le hc hx C ht en P K p q A]

theorem all_original {A : Piece (n+1)} (h : A ∈ (𝔇).nodes) :
    A ∈ (ofBands 𝔇 𝕟).sets := by
  apply (mem_ofBands 𝔇 𝕟).mpr
  by_cases e : A = univ
  · exact .inr (.inl e)
  exact .inl (Bands.node_level h e)

/-- Suppressing the lost-row alternative, rule (i) fires at the measured edge. -/
theorem rule_one (hr : 𝕣 ∉ P.P) (full : ¬Short hc hx C ht en P K)
    (h : Overloaded hc hx C ht en P) :
    RuleI 𝕟 C 𝕗 𝕣 𝕂 P.P := by
  obtain ⟨a,b,adj,big⟩ := h
  have le : 𝔹₀ a b univ ≤ 𝕧 a b univ := le_of_not_gt fun t => full ⟨a,b,univ,adj,t⟩
  rw [total_left,total_right] at le
  obtain ⟨he,hne⟩ := edgeGraph_adj.mp adj
  refine ⟨⟨P,rfl,a,b,he,hne⟩,?_⟩
  change cutSum (splitPoint x 𝕣) (Family.lift P.P) - 1 < 𝕋 a b
  have nt : P.P ≠ univ := fun e => hr (e ▸ mem_univ _)
  rw [cutSum_splitPoint_lift 𝕣 P.P hr]
  rw [Grid.excess,ite_eq_right nt] at big
  linarith only [big,le]


/-- Tests independent of the currently retained ancestors. -/
def allCuts (A : Piece (n+1) → Prop) (u v : Fin P.children.card) : Prop :=
  ¬ ∃ I, HeadTripod.Witness.admissible (d:=𝔇) 𝕟 𝕣 (fun _ => False) P.P I ∧
    HeadTripod.Witness.shortfall (x:=x) P.P (HeadTripod.Witness.amount (T:=K₀) 𝕟 C 𝔼 hc ht 𝕣 A P u v) I

theorem allCuts_pass {u v : Fin P.children.card}
    (test : allCuts hc hx C ht P 𝕂 u v)
    (money : cutSum x P.P - 2 ≤ 𝕋 u v) :
    HeadTripod.Witness.stop (T:=K₀) 𝕟 C 𝔼 hc ht 𝕣 𝕂 P u v := by
  refine ⟨money,?_⟩
  rintro ⟨I,h,short⟩
  exact test ⟨I,⟨h.1,fun _ _ _ no => no.elim,h.2.2⟩,short⟩

/-- Rule (iii) is a one-sided monotone test in the flexible mass on
both sides. No containment assertion about non-admissible sets is needed. -/
theorem rule_three (hr : 𝕣 ∉ P.P) (full : ¬Short hc hx C ht en P K)
    (h : PairWall hc hx C ht en P) :
    ∃ v w q, v ≠ w ∧ (D).large = {v,w} ∧ (G).Adj v q ∧
      ((G).deleteEdges {s(v,q)}).Reachable q w ∧
      cutSum x P.P - 2 ≤ 𝕋 v q ∧ allCuts hc hx C ht P 𝕂 v q := by
  obtain ⟨v,w,q,vw,large,adj,path,big,no⟩ := h
  have le (A : Piece (n+1)) : 𝔹₀ v q A ≤ 𝕧 v q A :=
    le_of_not_gt fun t => full ⟨v,q,A,adj,t⟩
  refine ⟨v,w,q,vw,large,adj,path,?_,?_⟩
  · have t := le univ
    rw [total_left,total_right] at t
    have nt : P.P ≠ univ := fun e => hr (e ▸ mem_univ _)
    rw [Grid.excess,ite_eq_right nt] at big
    exact big.le.trans t
  rintro ⟨I,adm,fail⟩
  apply no I adm.1 (fun A ha dis => adm.2.2 A (all_original (c:=c) (x:=x) (s:=s) (hs:=hs) ha) dis)
  rcases fail with first|second
  · exact .inl ((le _).trans_lt first)
  exact .inr ((le _).trans_lt second)

end Reservations.Review.Initial.Access.LowWalls
#print axioms Reservations.Review.Initial.Access.LowWalls.rule_three
