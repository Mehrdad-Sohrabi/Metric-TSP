import Reservations.SiteHeadChildren
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# The second loss, direction by direction
The first-drop weights keep a largest remaining share. Each row is
weighted by the probability of discarding the entire chain to P.
-/
noncomputable section
namespace Reservations.Laminar.HeadSite
open HeadT1
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins Column
open scoped Classical
set_option maxRecDepth 5500
set_option maxHeartbeats 4700000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
variable (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)
  (root : Fin n) (P : d.Region)
local notation "𝔼" => everyEdge d hx
local notation "𝔽" => ofBands d hn
local notation "𝕀" => Fin (Fintype.card C.Edge)
local notation "A" => regionNode hn P
local notation "W" => siteWeights C L hc hK (T := T) root
local notation "D" => cellOf hn C W
local notation "M" => shares C 𝔼 hc hK (T := T) root
local notation "I" => incoming hn C 𝔼 hc hK (T := T) W root P
local notation "K" => kept hn C 𝔼 hc hK (T := T) W root P
local notation "F" => cutoffOf hn C W root

theorem site_next_max {j : 𝕀} {b : Bool} {i : ℕ} (hi : D j b i = A) {U : Finset (Fin n)}
    (hu : U ∈ (L.localPlan P).final) :
    M j b U ≤ M j b (D j b (i+1)).val := by
  have hn' := ((L.final_iff_not_removed ((L.localPlan P).final_sub hu)).mp hu)
  have hv := stays_final hn C L W j b P (site_prefers C L hc hK root)
    (i := i) (congrArg Subtype.val hi)
  have hnV := (L.final_iff_not_removed ((L.localPlan P).final_sub hv)).mp hv
  obtain ⟨B,hB,hU⟩ := region_node_child hn P ((L.localPlan P).final_sub hu)
  have hnext : D j b (i+1) = (𝔽).freeNext (W j b) A := by
    rw [← hi]
    exact Family.freeSeq_succ _ _
  have h := Family.freeNext_max (w := W j b) ⟨B,hB⟩ B hB
  rw [← hnext,hU] at h
  have he (V : Finset (Fin n)) (hnv : V ∉ L.removals) : W j b V = M j b V := by
    rw [siteWeights,ite_eq_right hnv]
  rwa [he _ hn',he _ hnV] at h

def site_visitRow (r : HeadTripod.Rows C) (f : ℕ → ℝ) :=
  if Cleared C root r.1 then 0 else
    ∑ i ∈ range (sideOf (adjOf C r.1) r.2).card,
      if D r.1 r.2 i = A then f i * min 1 (max 0 (F r.1 r.2 i)) else 0

local notation "Z" => site_visitRow hn C L hc hK (T := T) root P

theorem site_row_mono (r : HeadTripod.Rows C) {f g : ℕ → ℝ}
    (h : ∀ i, D r.1 r.2 i = A → f i ≤ g i) : Z r f ≤ Z r g := by
  unfold site_visitRow
  split
  · exact le_rfl
  refine sum_le_sum fun i _ => ?_
  split
  · rename_i hi
    exact mul_le_mul_of_nonneg_right (h i hi) (le_min zero_le_one (le_max_left _ _))
  exact le_rfl

theorem site_row_nn (r : HeadTripod.Rows C) {f : ℕ → ℝ}
    (h : ∀ i, 0 ≤ f i) : 0 ≤ Z r f := by
  unfold site_visitRow
  split
  · exact le_rfl
  refine sum_nonneg fun i _ => ?_
  split
  · exact mul_nonneg (h _) (le_min zero_le_one (le_max_left _ _))
  exact le_rfl

theorem site_visits_rows (f : 𝕀 → Bool → ℕ → ℝ) :
    visits hn C W root P f = ∑ r : HeadTripod.Rows C, Z r (f r.1 r.2) := by
  unfold visits site_visitRow
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : Cleared C root j <;> simp only [h,↓reduceIte,sum_const_zero]

def site_rowTake (r : HeadTripod.Rows C) :=
  Z r (fun i => M r.1 r.2 (D r.1 r.2 (i+1)).val)

def site_rowShare (r : HeadTripod.Rows C) (V : Finset (Fin n)) :=
  Z r (fun _ => M r.1 r.2 V)

local notation "T₁" => site_rowTake hn C L hc hK (T := T) root P
local notation "J" => site_rowShare hn C L hc hK (T := T) root P

theorem site_rowShare_sum (V : Finset (Fin n)) : (∑ r, J r V) = I V :=
  (site_visits_rows hn C L hc hK (T := T) root P (fun j b _ => M j b V)).symm

theorem site_rowTake_sum : (∑ r, T₁ r) = K :=
  (site_visits_rows hn C L hc hK (T := T) root P
    (fun j b i => M j b (D j b (i+1)).val)).symm

theorem site_rowShare_le (r : HeadTripod.Rows C) {V : Finset (Fin n)}
    (hv : V ∈ (L.localPlan P).final) : J r V ≤ T₁ r :=
  site_row_mono hn C L hc hK root P r (fun _ hi => site_next_max hn C L hc hK root P hi hv)

theorem site_kept_le : K ≤ ∑ V ∈ (L.localPlan P).final, I V := by
  unfold HeadT1.incoming HeadT1.kept
  rw [← visits_sum hn C W root P (L.localPlan P).final (fun V j b _ => M j b V)]
  refine visits_le hn C W root P fun j b i _ hi => ?_
  exact single_le_sum (f := M j b) (fun _ _ => shares_nn C 𝔼 hc hK root j b _)
    (stays_final hn C L W j b P (site_prefers C L hc hK root) (i := i) (congrArg Subtype.val hi))

theorem site_kept_ge {V : Finset (Fin n)} (hv : V ∈ (L.localPlan P).final) : I V ≤ K := by
  rw [← site_rowShare_sum,← site_rowTake_sum]
  exact sum_le_sum fun r _ => site_rowShare_le hn C L hc hK root P r hv

end Reservations.Laminar.HeadSite
