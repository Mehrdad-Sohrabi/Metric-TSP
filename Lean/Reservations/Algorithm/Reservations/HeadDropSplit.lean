import Reservations.HeadDropVisits
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Exact first and second drops
A paid direction that passes through P sees a partition of its mass
by P's children. Splitting this partition by the actual removal list
charges every first drop to the corresponding outside incidence. Only
the remaining shares minus the retained share make up the second loss.
-/
noncomputable section
namespace Reservations.Laminar.HeadT1
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins Column
open scoped Classical
set_option maxHeartbeats 4900000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
variable (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)
  (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin n) → ℝ) (root : Fin n)
  (P : d.Region)
local notation "𝔽" => ofBands d hn
local notation "𝕀" => Fin (Fintype.card C.Edge)
local notation "A" => regionNode hn P
local notation "D" => cellOf hn C W
local notation "M" => shares C L hc hK (T := T) root
local notation "I" => incoming hn C L hc hK (T := T) W root P
local notation "Y" => localMass hn C L hc hK (T := T) W root
local notation "K" => kept hn C L hc hK (T := T) W root P

theorem mass_children (j : 𝕀) (b : Bool) (i : ℕ) (hi : D j b i = A) :
    M j b P.P = ∑ U ∈ P.children, M j b U := by
  have h : HeadTripod.AdditiveOn P.P (M j b) := by
    refine ⟨fun U _ => shares_nn C L hc hK root j b U,?_⟩
    intro U V hU hV hd
    exact massIn_union _ _ _ _ hd
      ((visits_hit hn C W P j b i hi).mono_left (union_subset hU hV))
  have hcov : P.children.attach.biUnion (fun U => U.val) = P.P := by
    ext u
    constructor
    · intro hu
      obtain ⟨V,_,hv⟩ := mem_biUnion.mp hu
      exact (P.mem_children.mp V.property).2 hv
    intro hu
    obtain ⟨V,hV,hv⟩ := P.children_cover hu
    exact mem_biUnion.mpr ⟨⟨V,hV⟩,mem_attach _ _,hv⟩
  have hp := h.parts (piece := fun U : ↥P.children => U.val)
    (fun U => (P.mem_children.mp U.property).2)
    (fun U V hne => P.children_disjoint U.property V.property
      (fun he => hne (Subtype.ext he))) P.children.attach
  rw [hcov] at hp
  exact hp.trans (sum_attach _ (M j b))

theorem visits_eq {f g : 𝕀 → Bool → ℕ → ℝ}
    (h : ∀ j b i, D j b i = A → f j b i = g j b i) :
    visits hn C W root P f = visits hn C W root P g :=
  le_antisymm (visits_le hn C W root P fun j b i _ hi => (h j b i hi).le)
    (visits_le hn C W root P fun j b i _ hi => (h j b i hi).ge)

theorem incoming_total : I P.P = ∑ U ∈ P.children, I U := by
  unfold incoming
  rw [← visits_sum hn C W root P P.children (fun U j b _ => M j b U)]
  exact visits_eq hn C W root P fun j b i hi => mass_children hn C L hc hK W root P j b i hi

theorem local_eq : Y A = I P.P - K := by
  unfold incoming kept
  rw [← visits_sub]
  have he : visits hn C W root P (fun j b i =>
      M j b (D j b i).val - M j b (D j b (i+1)).val) =
      visits hn C W root P (fun j b i => M j b P.P - M j b (D j b (i+1)).val) := by
    refine visits_eq hn C W root P fun j b i hi => ?_
    rw [hi]
    rfl
  rw [← he]
  rfl

def firstCost := ∑ s ∈ (L.localPlan P).steps, (I s.U + I s.V)
def secondCost := (∑ U ∈ (L.localPlan P).final, I U) - K

theorem local_split : Y A = firstCost hn C L hc hK (T := T) W root P +
    secondCost hn C L hc hK (T := T) W root P := by
  rw [local_eq,incoming_total,(L.localPlan P).decompose]
  unfold firstCost secondCost
  ring

theorem firstCost_le :
    firstCost hn C L hc hK (T := T) W root P ≤
      (L.localPlan P).outside * Child.distribution (Grid.excess x P.P) := by
  unfold firstCost Bands.Region.Schedule.outside
  rw [sum_mul]
  refine sum_le_sum fun s hs => ?_
  have h := (L.localPlan P).selected s hs
  rw [add_mul]
  exact add_le_add (incoming_le hn C L hc hK W root P (h.sub h.left))
    (incoming_le hn C L hc hK W root P (h.sub h.right))

theorem first_paid :
    (∑ P : d.Region, P.price * firstCost hn C L hc hK (T := T) W root P) ≤ L.exterior := by
  refine sum_le_sum fun R _ => mul_le_mul_of_nonneg_left ?_ (d.positive R.level).le
  have hn' : 0 ≤ (L.localPlan R).outside := sum_nonneg fun s _ =>
    add_nonneg (R.outer_nn hx _) (R.outer_nn hx _)
  exact (firstCost_le hn C L hc hK W root R).trans
    (mul_le_of_le_one_right hn' (HeadPole.F_le _))

end Reservations.Laminar.HeadT1
#print axioms Reservations.Laminar.HeadT1.first_paid
