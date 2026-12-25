import Reservations.HeadT1Transfer
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Applying the continuation payment after the first drop
Remaining children have priority over removed ones, even on a tie at
zero mass. The nonempty final schedule supplies a remaining child.
This ensures all continuing mass has a destination in the joint bill.
-/
noncomputable section
namespace Reservations.Laminar.HeadT1
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins Column
open scoped Classical
set_option maxHeartbeats 3900000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
variable (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)
  (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin n) → ℝ) (root : Fin n)
  (j : Fin (Fintype.card C.Edge)) (b : Bool) (P : d.Region)

local notation "D" => cellOf hn C W j b
local notation "𝔽" => ofBands d hn
local notation "A" => regionNode hn P

def PrefersRemaining : Prop :=
  ∀ a side U V, U ∈ L.removals → V ∉ L.removals → W a side U < W a side V

/-- The live mass used for the paper's chain, with a strict first drop. -/
def firstWeights (j : Fin (Fintype.card C.Edge)) (b : Bool) (U : Finset (Fin n)) :=
  if U ∈ L.removals then (-1:ℝ) else paperW C L hc hK (T := T) root j b U

theorem first_prefers : PrefersRemaining C L (firstWeights C L hc hK (T := T) root) := by
  intro a side U V hU hV
  unfold firstWeights
  rw [ite_eq_left hU,ite_eq_right hV,paperW,firstDrop,ite_eq_right hV]
  exact lt_of_lt_of_le (by norm_num : (-1:ℝ) < 0)
    (massIn_nonneg _ (clearedPor_nn C L hc hK root a) _ _ _)

theorem region_node_child {V : Finset (Fin n)} (hv : V ∈ P.children) :
    ∃ B ∈ (𝔽).children A, B.val = V := by
  let U : (𝔽).Node := ⟨V,(mem_ofBands d hn).mpr (.inl ⟨_,(P.mem_children.mp hv).1⟩)⟩
  refine ⟨U,(𝔽).mem_children.mpr ⟨?_,?_⟩,rfl⟩
  · change V ⊂ P.P
    refine lt_of_le_of_ne (P.mem_children.mp hv).2 ?_
    intro he
    exact P.not_lower le_rfl (he ▸ (P.mem_children.mp hv).1)
  · intro B hB lt
    apply (not_subset_of_ssubset ((𝔽).lt_iff.mp lt))
    intro u hu
    obtain ⟨Z,hZ,h⟩ := P.children_cover hu
    exact above_child d hn P hv hZ B.property hB h

theorem stays_final (hw : PrefersRemaining C L W) {i : ℕ} (hi : (D i).val = P.P) :
    (D (i+1)).val ∈ (L.localPlan P).final := by
  have he : D i = A := Subtype.ext hi
  have hnext := next_child hn C W j b P he
  apply (L.final_iff_not_removed hnext).mpr
  intro hm
  obtain ⟨V,hv⟩ := (L.localPlan P).final_nonempty
  have hV := (L.localPlan P).final_sub hv
  obtain ⟨B,hB,hvB⟩ := region_node_child hn P hV
  have hnV : B.val ∉ L.removals := hvB.symm ▸ ((L.final_iff_not_removed hV).mp hv)
  have h : D (i+1) = (𝔽).freeNext (W j b) A := by
    rw [← he]
    exact Family.freeSeq_succ _ _
  apply (hw j b _ _ hm hnV).not_ge
  rw [h]
  exact Family.freeNext_max ⟨B,hB⟩ B hB

theorem continuing_zero (hw : PrefersRemaining C L W) {V : Finset (Fin n)}
    (hv : V ∉ (L.localPlan P).final) :
    continuing hn C L hc hK (T := T) W root P V = 0 := by
  unfold continuing
  refine sum_eq_zero fun a _ => ?_
  split
  · exact rfl
  refine sum_eq_zero fun side _ => sum_eq_zero fun i _ => ?_
  apply ite_eq_right
  rintro ⟨h₁,h₂⟩
  exact hv (h₂ ▸ stays_final hn C L W a side P hw h₁)

theorem remaining_continuation (hw : PrefersRemaining C L W) :
    traffic hn C L hc hK (T := T) W root A -
      localMass hn C L hc hK (T := T) W root A ≤
    ∑ V ∈ (L.localPlan P).final, P.outer V *
      Child.distribution (min (Grid.excess x P.P) (Grid.excess x V)) := by
  rw [continuation_eq]
  have he := sum_subset (f := continuing hn C L hc hK (T := T) W root P)
    (L.localPlan P).final_sub (fun V _ hv => continuing_zero hn C L hc hK W root P hw hv)
  rw [← he]
  exact sum_le_sum fun V hv =>
    continuing_le hn C L hc hK W root P V ((L.localPlan P).final_sub hv)

end Reservations.Laminar.HeadT1
#print axioms Reservations.Laminar.HeadT1.remaining_continuation
