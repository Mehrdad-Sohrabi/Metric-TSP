import Reservations.HeadDropDebit
import Reservations.SiteHeadBoundary
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Bounding both kinds of traffic at a removed member
All its live portions have an original link incident with that member.
This gives the same incoming bound for the discarded and continued
mass, without independence of the thresholds.
-/
noncomputable section
namespace Reservations.Laminar.HeadSite
open TSPGap RecursiveTSP Finset Classical Grid Bands Purchase Purchase.Offer Cover Twins HeadT1
set_option maxHeartbeats 4300000
set_option maxRecDepth 5400
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
  (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)
  (W : Fin (Fintype.card C.Edge) → Bool → Piece n → ℝ) (root : Fin n)
local notation "𝔼" => everyEdge d hx
local notation "𝔽" => ofBands d hn
local notation "𝕀" => Fin (Fintype.card C.Edge)
local notation "D" => cellOf hn C W

theorem edge_credit_eq (A : Adjacency d) (U : Piece n) :
    edgeCredit U A (fun _ => True) =
    ∑ b : Bool, if sideOf A b = U then volume A else 0 := by
  rw [Fintype.sum_bool,edgeCredit,add_comm]
  simp [sideOf]

theorem start_bound {A : (𝔽).Node} (hw : PrefersRemaining C L W) (ha : A.val ∈ L.removals)
    (j : 𝕀) (b : Bool) :
    (if ∃ i ∈ range (sideOf (adjOf C j) b).card, D j b i = A then
        linkOut C 𝔼 hc hK (T := T) j A.val A.val * Child.distribution (Grid.excess x A.val)
      else 0) ≤ (if sideOf (adjOf C j) b = A.val then volume (adjOf C j) else 0) *
        Child.distribution (Grid.excess x A.val) := by
  have hf := HeadPole.F_nn (excess_nonneg x hx A.val ((𝔽).ne _ A.property))
  split
  · rename_i he
    obtain ⟨i,_,hi⟩ := he
    have hs := removed_starts hn C L W hw j b i (hi.symm ▸ ha)
    rw [hi] at hs
    rw [ite_eq_left hs]
    exact mul_le_mul_of_nonneg_right (enters_volume C hc hK j A.val) hf
  exact mul_nonneg (by split; exacts [volume_nn hx _,le_rfl]) hf

theorem removed_traffic {A : (𝔽).Node} (hw : PrefersRemaining C L W)
    (ha : A.val ∈ L.removals) :
    traffic hn C 𝔼 hc hK (T := T) W root A ≤
      inbound C A.val * Child.distribution (Grid.excess x A.val) := by
  have hf := HeadPole.F_nn (excess_nonneg x hx A.val ((𝔽).ne _ A.property))
  obtain ⟨v,hv⟩ := (𝔽).ne _ A.property
  by_cases hs : A.val = {v}
  · rw [(zero_node hn C 𝔼 hc hK (T := T) W root A (.inr ⟨v,hs⟩)).1]
    exact mul_nonneg (inbound_nn C hx A.val) hf
  obtain ⟨B,hb,_⟩ := (𝔽).point_child hv hs
  unfold traffic inbound atChild
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  split
  · exact mul_nonneg (edge_nn _ hx _ _) hf
  rename_i hcl
  rw [edge_credit_eq,sum_mul]
  refine sum_le_sum fun b _ => ?_
  exact (enters_le hn C 𝔼 hc hK W root j b A hcl ⟨B,hb⟩).trans
    (start_bound hn C L hc hK W hw ha j b)

theorem removed_incoming (P : d.Region) (hw : PrefersRemaining C L W) (ha : P.P ∈ L.removals) :
    HeadT1.incoming hn C 𝔼 hc hK (T := T) W root P P.P ≤
      inbound C P.P * Child.distribution (Grid.excess x P.P) := by
  have hf := HeadPole.F_nn (HeadPole.parent_excess_nn P hx)
  unfold HeadT1.incoming visits inbound atChild
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  split
  · exact mul_nonneg (edge_nn _ hx _ _) hf
  rename_i hcl
  rw [edge_credit_eq,sum_mul]
  refine sum_le_sum fun b _ => ?_
  exact (visit_direction hn C 𝔼 hc hK W root P P.P j b hcl).trans
    (start_bound hn C L hc hK W (A := regionNode hn P) hw ha j b)

end Reservations.Laminar.HeadSite
#print axioms Reservations.Laminar.HeadSite.removed_traffic
#print axioms Reservations.Laminar.HeadSite.removed_incoming
