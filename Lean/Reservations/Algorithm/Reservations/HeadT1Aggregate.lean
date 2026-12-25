import Reservations.HeadT1Priority
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# The averaged continuation charge over the entire grid
Only cells containing a positive loss have to be matched to the birth
ledger. Extra singletons and the top make no contribution.
-/
noncomputable section
namespace Reservations.Laminar.HeadT1
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins Column
open scoped Classical
set_option maxHeartbeats 4600000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
variable (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)
  (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin n) → ℝ) (root : Fin n)
  (j : Fin (Fintype.card C.Edge)) (b : Bool)
  (A : (ofBands d hn).Node)
local notation "𝔽" => ofBands d hn
local notation "D" => cellOf hn C W j b
local notation "ℓ" => lost hn C L hc hK (T := T) W root j b
local notation "Q" => traffic hn C L hc hK (T := T) W root
local notation "Y" => localMass hn C L hc hK (T := T) W root

theorem lost_zero (hcl : ¬ Cleared C root j) {i k : ℕ} (hi : i ≤ k)
    (h : root ∈ (D i).val ∨ ∃ v, (D i).val = {v}) : ℓ k = 0 := by
  rcases h with hr | ⟨v,hv⟩
  · exact (reached_free hn C W root j b hcl i hr).elim
  have hr := reached_free hn C W root j b hcl i
  have hne : (D i).val ≠ univ := fun he => hr (he.symm ▸ mem_univ root)
  have hf := reach_le (hx := hx) hn C W root j b hcl hi
  rw [Grid.excess,ite_eq_right hne,hv,hx.2.1 v] at hf
  have hh : min 1 (max 0 (cutoffOf hn C W root j b k)) = 0 := by
    apply le_antisymm
    · simpa [Child.distribution] using hf
    exact le_min zero_le_one (le_max_left _ _)
  rw [lost,hh,mul_zero]

theorem zero_node (h : root ∈ A.val ∨ ∃ v, A.val = {v}) :
    Q A = 0 ∧ Y A = 0 := by
  have hz (a : Fin (Fintype.card C.Edge)) (side : Bool) (ha : ¬ Cleared C root a)
      {i k : ℕ} (hi : cellOf hn C W a side i = A) (hk : i ≤ k) :
      lost hn C L hc hK (T := T) W root a side k = 0 :=
    lost_zero hn C L hc hK W root a side ha hk (by rw [hi]; exact h)
  constructor
  · unfold traffic
    refine sum_eq_zero fun a _ => ?_
    split
    · exact rfl
    rename_i ha
    refine sum_eq_zero fun side _ => sum_eq_zero fun i _ => ?_
    split
    · rename_i hi
      refine sum_eq_zero fun k _ => ?_
      split
      · rename_i hk
        exact hz a side ha hi hk
      exact rfl
    exact rfl
  unfold localMass
  refine sum_eq_zero fun a _ => ?_
  split
  · exact rfl
  rename_i ha
  refine sum_eq_zero fun side _ => sum_eq_zero fun i _ => ?_
  split
  · rename_i hi
    exact hz a side ha hi le_rfl
  exact rfl

def nodeFlow (U : Finset (Fin n)) : ℝ :=
  if h : U ∈ (𝔽).sets then Q ⟨U,h⟩ - Y ⟨U,h⟩ else 0

theorem flow_off {U : Finset (Fin n)} (h : U ∉ members c) :
    nodeFlow hn C L hc hK (T := T) W root U = 0 := by
  unfold nodeFlow
  split
  · rename_i hm
    have h' : root ∈ U ∨ ∃ v, U = {v} := by
      rcases (mem_ofBands d hn).mp hm with ⟨i,hi⟩|he|hs
      · by_cases ht : U = univ
        · exact .inl (ht.symm ▸ mem_univ root)
        exact (h ((shifted_cell hc d ht).mp hi).1).elim
      · exact .inl (he.symm ▸ mem_univ root)
      exact .inr hs
    obtain ⟨h₁,h₂⟩ := zero_node hn C L hc hK (T := T) W root ⟨U,hm⟩ h'
    rw [h₁,h₂,sub_zero]
  exact rfl

theorem total_flow :
    (∑ B : (𝔽).Node, birth hc d.u B.val * (Q B - Y B)) =
      ∑ P : d.Region, P.price * (Q (regionNode hn P) - Y (regionNode hn P)) := by
  let F := nodeFlow hn C L hc hK (T := T) W root
  let g := fun U => birth hc d.u U * F U
  have htop : F univ = 0 := flow_off hn C L hc hK W root
    (fun h => (member_info h).2 rfl)
  calc
    _ = ∑ B : (𝔽).Node, g B.val := by
      refine sum_congr rfl fun B _ => ?_
      unfold g F nodeFlow
      rw [dite_eq_left B.property]
    _ = ∑ U ∈ (𝔽).sets, g U := (sum_subtype (𝔽).sets (fun _ => Iff.rfl) g).symm
    _ = ∑ U, g U := by
      refine sum_subset (subset_univ _) fun U _ hU => ?_
      unfold g F nodeFlow
      rw [dite_eq_right hU,mul_zero]
    _ = ∑ U ∈ members c, g U := by
      symm
      refine sum_subset (subset_univ _) fun U _ hU => ?_
      unfold g F
      rw [flow_off hn C L hc hK W root hU,mul_zero]
    _ = ∑ P : d.Region, P.price * F P.P := sum_birth hc d F htop
    _ = _ := by
      refine sum_congr rfl fun P _ => ?_
      unfold F nodeFlow
      have hP : P.P ∈ (𝔽).sets := (regionNode hn P).property
      rw [dite_eq_left hP]
      <;> rfl

theorem flow_paid (hw : PrefersRemaining C L W) :
    (∑ B : (𝔽).Node, birth hc d.u B.val * (Q B - Y B)) ≤
      ∑ P : d.Region, P.price * ∑ V ∈ (L.localPlan P).final,
        P.outer V * Child.distribution (min (Grid.excess x P.P) (Grid.excess x V)) := by
  rw [total_flow]
  exact sum_le_sum fun P _ => mul_le_mul_of_nonneg_left
    (remaining_continuation hn C L hc hK W root P hw) (d.positive P.level).le

end Reservations.Laminar.HeadT1
#print axioms Reservations.Laminar.HeadT1.flow_paid
