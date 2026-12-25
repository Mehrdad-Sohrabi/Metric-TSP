import Reservations.HeadDropDebit
import Reservations.SiteHeadPrefix
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Carrying the live site portions to their remaining destinations
Only the portion lookup uses the schedule accepting all paid edges.
All selected children, removed cells and incidence payments still
refer to the actual removal schedule.
-/
noncomputable section
namespace Reservations.Laminar.HeadSite
open HeadT1
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins Column
open scoped Classical
set_option maxRecDepth 5500
set_option maxHeartbeats 3900000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
variable (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)
  (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin n) → ℝ) (root : Fin n)
  (j : Fin (Fintype.card C.Edge)) (b : Bool) (P : d.Region)

local notation "𝔼" => everyEdge d hx
local notation "D" => cellOf hn C W j b
local notation "𝔽" => ofBands d hn
local notation "A" => regionNode hn P


def siteWeights (j : Fin (Fintype.card C.Edge)) (b : Bool) (U : Finset (Fin n)) :=
  if U ∈ L.removals then (-1:ℝ) else shares C 𝔼 hc hK (T := T) root j b U

theorem site_prefers : PrefersRemaining C L (siteWeights C L hc hK (T := T) root) := by
  intro a side U V hU hV
  rw [siteWeights,siteWeights,ite_eq_left hU,ite_eq_right hV]
  exact lt_of_lt_of_le (by norm_num : (-1:ℝ) < 0) (shares_nn C 𝔼 hc hK root _ _ _)

theorem site_continuing_zero (hw : PrefersRemaining C L W) {V : Finset (Fin n)}
    (hv : V ∉ (L.localPlan P).final) :
    continuing hn C 𝔼 hc hK (T := T) W root P V = 0 := by
  unfold continuing
  refine sum_eq_zero fun a _ => ?_
  split
  · exact rfl
  refine sum_eq_zero fun side _ => sum_eq_zero fun i _ => ?_
  apply ite_eq_right
  rintro ⟨h₁,h₂⟩
  exact hv (h₂ ▸ stays_final hn C L W a side P hw h₁)

theorem site_remaining_continuation (hw : PrefersRemaining C L W) :
    traffic hn C 𝔼 hc hK (T := T) W root A -
      localMass hn C 𝔼 hc hK (T := T) W root A ≤
    ∑ V ∈ (L.localPlan P).final, P.outer V *
      Child.distribution (min (Grid.excess x P.P) (Grid.excess x V)) := by
  rw [continuation_eq]
  have he := sum_subset (f := continuing hn C 𝔼 hc hK (T := T) W root P)
    (L.localPlan P).final_sub (fun V _ hv => site_continuing_zero hn C L hc hK W root P hw hv)
  rw [← he]
  exact sum_le_sum fun V hv =>
    continuing_le hn C 𝔼 hc hK W root P V ((L.localPlan P).final_sub hv)

theorem site_flow_paid (hw : PrefersRemaining C L W) :
    (∑ B : (𝔽).Node, birth hc d.u B.val * (traffic hn C 𝔼 hc hK (T := T) W root B - localMass hn C 𝔼 hc hK (T := T) W root B)) ≤
      ∑ P : d.Region, P.price * ∑ V ∈ (L.localPlan P).final,
        P.outer V * Child.distribution (min (Grid.excess x P.P) (Grid.excess x V)) := by
  rw [total_flow]
  exact sum_le_sum fun P _ => mul_le_mul_of_nonneg_left
    (site_remaining_continuation hn C L hc hK W root P hw) (d.positive P.level).le


local notation "I" => incoming hn C 𝔼 hc hK (T := T) W root P
local notation "K" => kept hn C 𝔼 hc hK (T := T) W root P
local notation "Y" => localMass hn C 𝔼 hc hK (T := T) W root

def site_firstCost := ∑ s ∈ (L.localPlan P).steps, (I s.U + I s.V)
def site_secondCost := (∑ U ∈ (L.localPlan P).final, I U) - K

theorem site_local_split : Y A = site_firstCost hn C L hc hK (T := T) W root P +
    site_secondCost hn C L hc hK (T := T) W root P := by
  rw [local_eq,incoming_total,(L.localPlan P).decompose]
  unfold site_firstCost site_secondCost
  ring

theorem site_firstCost_le :
    site_firstCost hn C L hc hK (T := T) W root P ≤
      (L.localPlan P).outside * Child.distribution (Grid.excess x P.P) := by
  unfold site_firstCost Bands.Region.Schedule.outside
  rw [sum_mul]
  refine sum_le_sum fun s hs => ?_
  have h := (L.localPlan P).selected s hs
  rw [add_mul]
  exact add_le_add (HeadT1.incoming_le hn C 𝔼 hc hK W root P (h.sub h.left))
    (HeadT1.incoming_le hn C 𝔼 hc hK W root P (h.sub h.right))

theorem site_first_paid :
    (∑ P : d.Region, P.price * site_firstCost hn C L hc hK (T := T) W root P) ≤ L.exterior := by
  refine sum_le_sum fun R _ => mul_le_mul_of_nonneg_left ?_ (d.positive R.level).le
  have hn' : 0 ≤ (L.localPlan R).outside := sum_nonneg fun s _ =>
    add_nonneg (R.outer_nn hx _) (R.outer_nn hx _)
  exact (site_firstCost_le hn C L hc hK W root R).trans
    (mul_le_of_le_one_right hn' (HeadPole.F_le _))

end Reservations.Laminar.HeadSite

#print axioms Reservations.Laminar.HeadSite.site_flow_paid
#print axioms Reservations.Laminar.HeadSite.site_first_paid
