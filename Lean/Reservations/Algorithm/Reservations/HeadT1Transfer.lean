import Reservations.HeadT1Node
import Reservations.HeadT1Destination
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Decomposing the continuation Q_D−L_D by destination
The free chain follows an actual child of the original region. The
total continuation is the sum over those children, with no repeats.
-/
noncomputable section
namespace Reservations.Laminar.HeadT1
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins Column
open scoped Classical
set_option maxHeartbeats 3850000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
variable (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)
  (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin n) → ℝ) (root : Fin n)
  (j : Fin (Fintype.card C.Edge)) (b : Bool) (P : d.Region)

local notation "D" => cellOf hn C W j b
local notation "m" => Finset.card (sideOf (adjOf C j) b)
local notation "ℓ" => lost hn C L hc hK (T := T) W root j b
local notation "𝔽" => ofBands d hn
local notation "A" => regionNode hn P

theorem child_of_region {V : (𝔽).Node} (hV : V ∈ (𝔽).children A) :
    V.val ∈ P.children := by
  obtain ⟨lt,maximal⟩ := (𝔽).mem_children.mp hV
  have sub : V.val ⊂ P.P := lt
  obtain ⟨u,hu⟩ := (𝔽).ne _ V.property
  obtain ⟨U,hU,hu'⟩ := P.children_cover (sub.1 hu)
  have hmem : U ∈ (𝔽).sets := (mem_ofBands d hn).mpr (.inl ⟨_,(P.mem_children.mp hU).1⟩)
  have heq : V.val = U := by
    by_contra hne
    rcases (𝔽).laminar _ V.property _ hmem with h|h|h
    · let B : (𝔽).Node := ⟨U,hmem⟩
      have hl : B < A := by
        change U ⊂ P.P
        refine lt_of_le_of_ne (P.mem_children.mp hU).2 ?_
        intro he
        exact P.not_lower le_rfl (he ▸ (P.mem_children.mp hU).1)
      exact maximal B ((𝔽).lt_iff.mpr (lt_of_le_of_ne h hne)) hl
    · apply (not_subset_of_ssubset sub)
      intro v hv
      obtain ⟨Z,hZ,hv'⟩ := P.children_cover hv
      exact above_child d hn P hU hZ V.property (lt_of_le_of_ne h (Ne.symm hne)) hv'
    exact disjoint_left.mp h hu hu'
  rw [heq]
  exact hU

theorem next_child {i : ℕ} (hi : D i = A) : (D (i+1)).val ∈ P.children := by
  obtain ⟨u,hu⟩ := P.upper.nonempty
  obtain ⟨V,hV,_⟩ := P.children_cover hu
  apply child_of_region hn P
  have he : D (i+1) = (𝔽).freeNext (W j b) (D i) := Family.freeSeq_succ _ _
  rw [he,hi]
  exact Family.freeNext_child (region_children hn P V hV)

theorem direction_transfer :
    enters hn C L hc hK (T := T) W root j b A -
      drops hn C L hc hK (T := T) W root j b A =
    ∑ V ∈ P.children, viaChild hn C L hc hK (T := T) W root j b P V := by
  unfold enters drops viaChild
  rw [← sum_sub_distrib]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  by_cases he : D i = A
  · have hv := next_child hn C W j b P he
    rw [ite_eq_left he,ite_eq_left he,suffix_step _ (mem_range.mp hi),add_sub_cancel_left]
    have hP : (D i).val = P.P := congrArg Subtype.val he
    simp only [hP,true_and]
    rw [sum_ite_eq,ite_eq_left hv]
  · have hP : (D i).val ≠ P.P := fun h => he (Subtype.ext h)
    simp [he,hP]

theorem continuation_eq :
    traffic hn C L hc hK (T := T) W root A -
      localMass hn C L hc hK (T := T) W root A =
    ∑ V ∈ P.children, continuing hn C L hc hK (T := T) W root P V := by
  unfold traffic localMass continuing
  rw [← sum_sub_distrib]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  by_cases hcl : Cleared C root a
  · simp [hcl]
  simp only [ite_eq_right hcl,← sum_sub_distrib]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun side _ => direction_transfer hn C L hc hK W root a side P

end Reservations.Laminar.HeadT1
#print axioms Reservations.Laminar.HeadT1.continuation_eq
