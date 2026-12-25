import Reservations.ProposalGrid
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! # Lesser pole shares by opposite original cell in the actual normalized matrix -/
noncomputable section
namespace Reservations.Laminar.HeadSite.Access
open HeadT1
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins HeadPole
open Exterior.Proposals
open scoped Classical
set_option maxRecDepth 6000
set_option maxHeartbeats 3200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
variable (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)
  (root : Fin n) (P : d.Region)
local notation "𝔼" => everyEdge d hx
local notation "𝔽" => ofBands d hn
local notation "𝕀" => Fin (Fintype.card C.Edge)
local notation "𝔸" => regionNode hn P
local notation "W" => siteWeights C L hc hK (T := T) root
local notation "D" => cellOf hn C W
local notation "J" => site_rowShare hn C L hc hK (T:=T) root P
local notation "𝕄" => shares C 𝔼 hc hK (T:=T) root
local notation "F" => Child.distribution (Grid.excess x P.P)
local notation "κ" => cutoffOf hn C W root


variable (S : Finset (HeadTripod.Rows C)) (v w : Fin P.children.card)
local notation "𝕍" => P.kid v
local notation "𝕎" => P.kid w
local notation "𝕖" => ex x P.P

def less (r : HeadTripod.Rows C) := min (J r 𝕍 / F) (J r 𝕎 / F)
def sources := S.filter fun r => 0 < less hn C L hc hK (T:=T) root P v w r
def amount (A : Piece n) :=
  ∑ r ∈ (sources hn C L hc hK (T:=T) root P S v w).filter (fun r => source C r ⊆ A),
    less hn C L hc hK (T:=T) root P v w r
def lesser := ∑ r ∈ S, less hn C L hc hK (T:=T) root P v w r
def width := lesser hn C L hc hK (T:=T) root P S v w - 𝕖/2

local notation "𝕃" => less hn C L hc hK (T:=T) root P v w
local notation "𝕊" => sources hn C L hc hK (T:=T) root P S v w
local notation "𝕡" => amount hn C L hc hK (T:=T) root P S v w
local notation "𝕝" => lesser hn C L hc hK (T:=T) root P S v w
local notation "𝕦" => width hn C L hc hK (T:=T) root P S v w

theorem less_nn (r : HeadTripod.Rows C) : 0 ≤ 𝕃 r :=
  le_min (div_nonneg (site_share_nn hn C L hc hK root P r _) (F_nn (parent_excess_nn P hx)))
    (div_nonneg (site_share_nn hn C L hc hK root P r _) (F_nn (parent_excess_nn P hx)))

theorem less_sum : (∑ r ∈ 𝕊, 𝕃 r) = 𝕝 := by
  refine sum_subset (filter_subset _ _) ?_
  intro r hr h
  exact le_antisymm (not_lt.mp fun hp => h (mem_filter.mpr ⟨hr,hp⟩))
    (less_nn hn C L hc hK root P v w r)

theorem origins {r : HeadTripod.Rows C} (hr : r ∈ 𝕊) :
    source C r ∈ d.nodes ∧ Disjoint (source C r) P.P :=
  ⟨node_child _ (source_mem C r),(source_apart hn C L hc hK root P r 𝕍
    ((mem_filter.mp hr).2.trans_le (min_le_left _ _))).symm⟩

theorem on_side {A : Piece n} (hd : Disjoint P.P A) :
    𝕡 A ≤ pairSum x 𝕍 A ∧ 𝕡 A ≤ pairSum x 𝕎 A := by
  constructor
  · refine (sum_le_sum (fun r _ => min_le_left _ _)).trans
      (rows_capacity hn C L hc hK root P (hd.mono_left (P.mem_children.mp (P.kid_mem v)).2)
        ?_ (fun _ hr => (mem_filter.mp hr).2))
    intro r hr
    exact ((mem_filter.mp (mem_filter.mp hr).1).2.trans_le (min_le_left _ _))
  refine (sum_le_sum (fun r _ => min_le_right _ _)).trans
    (rows_capacity hn C L hc hK root P (hd.mono_left (P.mem_children.mp (P.kid_mem w)).2)
      ?_ (fun _ hr => (mem_filter.mp hr).2))
  intro r hr
  exact ((mem_filter.mp (mem_filter.mp hr).1).2.trans_le (min_le_right _ _))

theorem half_side {A : Piece n} (hd : Disjoint P.P A) (hne : v ≠ w) :
    𝕡 A ≤ pairSum x P.P A/2 := by
  obtain ⟨h₁,h₂⟩ := on_side hn C L hc hK (T:=T) root P S v w hd
  have h := add_le_add h₁ h₂
  have hv := P.kid_mem v
  have hw := P.kid_mem w
  have hs : 𝕍 ∪ 𝕎 ⊆ P.P := union_subset (P.mem_children.mp hv).2 (P.mem_children.mp hw).2
  have he := HeadTripod.child_separation P v w hne
  rw [← pairSum_union_left x _ he,pairSum_comm] at h
  rw [pairSum_comm]
  linarith only [h,Admissible.pair_mono hx A hs]

theorem split_sources {A B Q : Piece n}
    (split : ∀ r ∈ 𝕊, source C r ⊆ Q → source C r ⊆ A ∨ source C r ⊆ B) :
    𝕡 Q ≤ 𝕡 A + 𝕡 B := by
  rw [amount,amount,amount,sum_filter,sum_filter,sum_filter,← sum_add_distrib]
  refine sum_le_sum fun r hr => ?_
  have h := (mem_filter.mp hr).2.le
  have := split r hr
  split_ifs <;> first | linarith only [h] | tauto

theorem split_total {A B : Piece n}
    (split : ∀ r ∈ 𝕊, source C r ⊆ A ∨ source C r ⊆ B) : 𝕝 ≤ 𝕡 A + 𝕡 B := by
  have hs := split_sources hn C L hc hK (T:=T) root P S v w (Q:=univ) (fun r hr _ => split r hr)
  rw [amount] at hs
  simpa only [subset_univ,filter_true,less_sum] using hs

theorem split_above (A : Piece n) {B : Piece n} (hb : B ∈ d.nodes) (sub : P.P ⊆ B) :
    𝕡 A ≤ 𝕡 (A ∩ B) + 𝕡 (A \ B) := by
  refine split_sources hn C L hc hK root P S v w fun r hr hA => ?_
  obtain ⟨ho,hd⟩ := origins hn C L hc hK root P S v w hr
  by_cases he : source C r = B
  · exact .inl (subset_inter hA he.le)
  rcases nodes_nested d _ ho _ hb he with h|h|h
  · exact .inr fun u hu => mem_sdiff.mpr ⟨hA hu,disjoint_left.mp h hu⟩
  · exact .inl (subset_inter hA h.1)
  obtain ⟨u,hu⟩ := P.upper.nonempty
  exact (disjoint_left.mp hd (h.1 (sub hu)) hu).elim

end Reservations.Laminar.HeadSite.Access
#print axioms Reservations.Laminar.HeadSite.Access.half_side
#print axioms Reservations.Laminar.HeadSite.Access.split_above
