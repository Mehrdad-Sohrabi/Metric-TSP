import Reservations.ProposalNextPeak
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Actual row mass entering a node from above its immediate parent

Row capacity is first proved for any collection of rows whose sources
lie on one side. Apply this to the complement of the incoming parent.
-/
noncomputable section
namespace Reservations.Laminar.HeadSite.Access
open HeadT1
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins HeadPole Column
open Exterior.Proposals
open scoped Classical
set_option maxRecDepth 6900
set_option maxHeartbeats 3200000
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {T : Finset (Label (n+1))}
variable (hn : 0 < n+1) (C : ChildTrees d) {hx : x ∈ subtourLP (n+1)} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label (n+1))} (hK : IsKruskal (-c) K₀) (P : d.Region)
local notation "𝕣" => Fin.last n
local notation "D" => site_lossCell hn C L hc hK (T:=T) 𝕣 P
local notation "E" => Grid.excess x P.P
local notation "J" => site_rowShare hn C L hc hK (T:=T) 𝕣 P
local notation "F" => Child.distribution (Grid.excess x P.P)

theorem parent_region (hc : IsMetric c) (hr : 𝕣 ∉ P.P) : ∃ R : d.Region, P.P ∈ R.children := by
  obtain ⟨hm,he⟩ := region_birth hc P (fun h => hr (h ▸ mem_univ _))
  have hk := (prices_nn hc (shift_ok d) hm).2.2.1
  have hp : 0 < (rho:ℝ) := by norm_num [rho]
  have hl : (Column.mu:ℝ)*birth hc d.u P.P ≤ arrival hc d.u P.P :=
    sub_nonneg.mp (by simpa only [zero_mul] using ((le_div_iff₀ hp).mp hk))
  rw [he] at hl
  exact child_exists hc hm ((mul_pos (by norm_num [Column.mu,rho]) (d.positive P.level)).trans_le hl)

theorem normalized_capacity {S : Finset (HeadTripod.Rows C)} {A : Piece (n+1)}
    (hd : Disjoint P.P A) (ha : ∀ r ∈ S, source C r ⊆ A) :
    ∑ i ∈ S, (D).mass i ≤ pairSum x P.P A := by
  have hc' (v : Fin P.children.card) :
      ∑ i ∈ S, (D).share i v ≤ pairSum x A (P.kid v) := by
    let Y := S.filter (fun i => 0 < (D).share i v)
    have h₁ : ∑ i ∈ S, (D).share i v = ∑ i ∈ Y, (D).share i v := by
      symm
      refine sum_subset (filter_subset _ _) fun i hi h => ?_
      exact le_antisymm (le_of_not_gt fun hh => h (mem_filter.mpr ⟨hi,hh⟩))
        (div_nonneg (site_share_nn hn C L hc hK 𝕣 P i _) (F_nn (parent_excess_nn P hx)))
    rw [h₁,pairSum_comm]
    exact rows_capacity hn C L hc hK 𝕣 P
      (hd.mono_left (P.mem_children.mp (P.kid_mem v)).2)
      (fun i hi => (mem_filter.mp hi).2) (fun i hi => ha i (mem_filter.mp hi).1)
  change (∑ i ∈ S, ∑ v ∈ HeadTripod.remaining L P, (D).share i v) ≤ _
  rw [sum_comm]
  refine (sum_le_sum fun v _ => hc' v).trans ?_
  rw [HeadT1.rem_sum L P (pairSum x A),P.union_mass A (L.localPlan P).final_sub,pairSum_comm x P.P A]
  refine Admissible.pair_mono hx A ?_
  intro v hv
  obtain ⟨U,hU,hu⟩ := mem_biUnion.mp hv
  exact (P.mem_children.mp ((L.localPlan P).final_sub hU)).2 hu

theorem row_origin {i : HeadTripod.Rows C} (hi : 0 < (D).mass i) :
    source C i ∈ d.nodes ∧ Disjoint (source C i) P.P := by
  refine ⟨node_child _ (source_mem C i),?_⟩
  by_contra hh
  change 0 < ∑ v ∈ HeadTripod.remaining L P, J i (P.kid v)/F at hi
  refine hi.not_ge (sum_nonpos fun v _ => le_of_not_gt fun hv => ?_)
  exact hh (source_apart hn C L hc hK 𝕣 P i (P.kid v) hv).symm

def testedSource (R : d.Region) (i : HeadTripod.Rows C) := source C i ⊆ R.P

theorem higher_capacity {R : d.Region} (hR : P.P ∈ R.children) :
    (D).hitMass (fun i => ¬testedSource C R i) ≤ incomingOuter d P.P := by
  have sub := (R.mem_children.mp hR).2
  have hd : Disjoint P.P R.Pᶜ := disjoint_left.mpr fun _ hv hv' => (mem_compl.mp hv') (sub hv)
  let S := (D).live.filter fun i => ¬testedSource C R i ∧ 0 < (D).mass i
  rw [incomingOuter_eq hR]
  refine le_trans (b:= ∑ i ∈ S, (D).mass i) ?_ ?_
  · unfold S
    rw [HeadTripod.Cell.hitMass,sum_filter]
    refine sum_le_sum fun i hi => ?_
    by_cases h : testedSource C R i
    · simp only [h,not_true_eq_false,false_and,ite_false,le_refl]
    rw [ite_eq_left h]
    split
    · exact le_rfl
    next hf => exact le_of_not_gt fun hh => hf ⟨h,hh⟩
  refine normalized_capacity hn C L hc hK P hd ?_
  intro i hi
  obtain ⟨h₁,h₂⟩ := (mem_filter.mp hi).2
  obtain ⟨ho,hp⟩ := row_origin hn C L hc hK P h₂
  have he : source C i ≠ R.P := fun h => h₁ h.le
  rcases nodes_nested d _ ho _ (Bands.node_region R) he with hu|hu|hu
  · exact fun v hv => mem_compl.mpr (disjoint_left.mp hu hv)
  · exact (h₁ hu.1).elim
  obtain ⟨v,hv⟩ := P.upper.nonempty
  exact (disjoint_left.mp hp (hu.1 (sub hv)) hv).elim

end Reservations.Laminar.HeadSite.Access
#print axioms Reservations.Laminar.HeadSite.Access.parent_region
#print axioms Reservations.Laminar.HeadSite.Access.normalized_capacity
#print axioms Reservations.Laminar.HeadSite.Access.higher_capacity
