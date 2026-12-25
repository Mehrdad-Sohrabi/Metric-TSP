import Reservations.HeadDrop
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Regional first and second losses, and skipped levels
Only proper, root-free, remaining cells receive the skipped payment.
Local losses are charged at their actual birth regions.
-/
noncomputable section
namespace Reservations.Laminar.HeadT1
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins Column
open scoped Classical
set_option maxHeartbeats 4450000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
variable (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)
  (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin n) → ℝ) (root : Fin n)
  (A : (ofBands d hn).Node)

local notation "𝔽" => ofBands d hn
local notation "Q" => traffic hn C L hc hK (T := T) W root
local notation "Y" => localMass hn C L hc hK (T := T) W root

def onGrid (d : Bands c x) (hn : 0 < n) (f : (ofBands d hn).Node → ℝ) (U : Finset (Fin n)) : ℝ :=
  if h : U ∈ (ofBands d hn).sets then f ⟨U,h⟩ else 0

include hc in
theorem onGrid_off {f : (𝔽).Node → ℝ}
    (hz : ∀ B : (𝔽).Node, B.val = univ ∨ (∃ v, B.val = {v}) → f B = 0)
    {U : Finset (Fin n)} (h : U ∉ members c) : onGrid d hn f U = 0 := by
  unfold onGrid
  split
  · rename_i hm
    apply hz
    rcases (mem_ofBands d hn).mp hm with ⟨i,hi⟩|he|hs
    · by_cases ht : U = univ
      · exact .inl ht
      exact (h ((shifted_cell hc d ht).mp hi).1).elim
    · exact .inl he
    exact .inr hs
  exact rfl

include hc in
theorem sum_grid (f : (𝔽).Node → ℝ) (weight : Finset (Fin n) → ℝ)
    (hz : ∀ B : (𝔽).Node, B.val = univ ∨ (∃ v, B.val = {v}) → f B = 0) :
    (∑ B : (𝔽).Node, weight B.val * f B) =
      ∑ U ∈ members c, weight U * onGrid d hn f U := by
  let g := fun U => weight U * onGrid d hn f U
  calc
    _ = ∑ B : (𝔽).Node, g B.val := by
      refine sum_congr rfl fun B _ => ?_
      unfold g onGrid
      rw [dite_eq_left B.property]
    _ = ∑ U ∈ (𝔽).sets, g U := (sum_subtype (𝔽).sets (fun _ => Iff.rfl) g).symm
    _ = ∑ U, g U := by
      refine sum_subset (subset_univ _) fun U _ hU => ?_
      unfold g onGrid
      rw [dite_eq_right hU,mul_zero]
    _ = _ := by
      symm
      refine sum_subset (subset_univ _) fun U _ hU => ?_
      rw [onGrid_off hn hc hz hU,mul_zero]

theorem sum_local :
    (∑ B : (𝔽).Node, birth hc d.u B.val * Y B) =
      ∑ P : d.Region, P.price * Y (regionNode hn P) := by
  have hz : ∀ B : (𝔽).Node, B.val = univ ∨ (∃ v, B.val = {v}) → Y B = 0 := by
    intro B h
    exact (zero_node hn C L hc hK W root B
      (Or.imp (fun he : B.val = univ => he.symm ▸ mem_univ root) id h)).2
  have ht : onGrid d hn Y univ = 0 := onGrid_off hn hc hz (fun h => (member_info h).2 rfl)
  rw [sum_grid hn hc _ _ hz,sum_birth hc d _ ht]
  refine sum_congr rfl fun P _ => ?_
  have hp : P.P ∈ (𝔽).sets := (regionNode hn P).property
  rw [onGrid,dite_eq_left hp]
  rfl

def capQ (U : Finset (Fin n)) : ℝ :=
  if root ∈ U ∨ U ∈ L.removals then 0 else
    (2+Grid.excess x U) * Child.distribution (Grid.excess x U)

theorem capQ_nn {U : Finset (Fin n)} (hU : U.Nonempty) :
    0 ≤ capQ L root U := by
  have he := excess_nonneg x hx U hU
  unfold capQ
  split
  · exact le_rfl
  exact mul_nonneg (add_nonneg zero_le_two he) (HeadPole.F_nn he)

theorem traffic_cap (hw : PrefersRemaining C L W) :
    Q A ≤ capQ L root A.val := by
  unfold capQ
  split
  · rename_i h
    rcases h with hr|hm
    · exact (zero_node hn C L hc hK W root A (.inl hr)).1.le
    exact (no_traffic hn C L hc hK W root A hw hm).le
  rename_i h
  obtain ⟨hr,_⟩ := not_or.mp h
  have hne : A.val ≠ univ := fun he => hr (he.symm ▸ mem_univ root)
  obtain ⟨v,hv⟩ := (𝔽).ne _ A.property
  by_cases hs : A.val = {v}
  · rw [(zero_node hn C L hc hK (T := T) W root A (.inr ⟨v,hs⟩)).1]
    have he := excess_nonneg x hx _ ((𝔽).ne _ A.property)
    exact mul_nonneg (add_nonneg zero_le_two he) (HeadPole.F_nn he)
  obtain ⟨B,hb,_⟩ := (𝔽).point_child hv hs
  exact traffic_le hn C L hc hK W root A ⟨B,hb⟩ hne

theorem sum_skipped (hw : PrefersRemaining C L W) :
    (∑ B : (𝔽).Node, skipped hc d.u B.val * Q B) ≤
      ∑ U ∈ members c, skipped hc d.u U * capQ L root U := by
  have hz : ∀ B : (𝔽).Node, B.val = univ ∨ (∃ v, B.val = {v}) → Q B = 0 := by
    intro B h
    exact (zero_node hn C L hc hK W root B
      (Or.imp (fun he : B.val = univ => he.symm ▸ mem_univ root) id h)).1
  rw [sum_grid hn hc _ _ hz]
  refine sum_le_sum fun U hu => mul_le_mul_of_nonneg_left ?_ (prices_nn hc (shift_ok d) hu).2.2.1
  unfold onGrid
  split
  · rename_i hm
    exact traffic_cap hn C L hc hK W root ⟨U,hm⟩ hw
  exact capQ_nn L root (Grid.member_info hu).1

end Reservations.Laminar.HeadT1
