import Reservations.HeadT1Reached
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# The price telescoping identity of Eq. head:chain
For every uncleared direction we retain its original link price to
the actual loss. Only cells reached by the common threshold contribute.
Thus a positive continuation visits an immediate child of positive
arrival price, even in the presence of extra free singletons.
-/
noncomputable section
namespace Reservations.Laminar.HeadT1
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins Column
open scoped Classical
set_option maxHeartbeats 4200000

def suffixMass (m : ℕ) (l : ℕ → ℝ) (i : ℕ) :=
  ∑ j ∈ range m, if i ≤ j then l j else 0

theorem suffix_step {m i : ℕ} (l : ℕ → ℝ) (hi : i < m) :
    suffixMass m l i = l i + suffixMass m l (i+1) := by
  have he : l i = ∑ j ∈ range m, if i = j then l j else 0 := by
    rw [sum_ite_eq,ite_eq_left (mem_range.mpr hi)]
  unfold suffixMass
  conv_rhs => lhs; rw [he]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  split_ifs <;> first | omega | ring

theorem telescope {m : ℕ} (l a b k : ℕ → ℝ)
    (hp : ∀ i, a i = (Column.mu:ℝ)*b i + (rho:ℝ)*k i)
    (hstep : ∀ i, suffixMass m l (i+1) ≠ 0 → a (i+1) = b i) :
    a 0 * (∑ j ∈ range m, l j) =
      ∑ i ∈ range m, ((Column.mu:ℝ)*b i*l i + (rho:ℝ)*k i*suffixMass m l i +
        (rho:ℝ)*b i*suffixMass m l (i+1)) := by
  have he : suffixMass m l m = 0 :=
    sum_eq_zero fun j hj => ite_eq_right (not_le.mpr (mem_range.mp hj))
  have hz : suffixMass m l 0 = ∑ j ∈ range m, l j := by simp [suffixMass]
  have h := Finset.sum_range_sub' (fun i => a i*suffixMass m l i) m
  rw [he,mul_zero,sub_zero,hz] at h
  refine h.symm.trans (sum_congr rfl fun i hi => ?_)
  have hm : a (i+1)*suffixMass m l (i+1) = b i*suffixMass m l (i+1) := by
    by_cases h0 : suffixMass m l (i+1) = 0
    · rw [h0,mul_zero,mul_zero]
    rw [hstep i h0]
  rw [hm,hp i,suffix_step l (mem_range.mp hi),Grid.mu_eq]
  ring

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
variable (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)
  (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin n) → ℝ) (root : Fin n)
  (j : Fin (Fintype.card C.Edge)) (b : Bool)

theorem child_price {P V : (ofBands d hn).Node} (hv : V ∈ (ofBands d hn).children P)
    (hP : P.val ≠ univ) (hV : ¬ ∃ u, V.val = {u}) :
    arrival hc d.u V.val = birth hc d.u P.val := by
  have hlt : V.val ⊂ P.val := ((ofBands d hn).mem_children.mp hv).1
  have hne : V.val ≠ univ := fun he => (not_subset_of_ssubset hlt) (he.symm ▸ subset_univ _)
  obtain ⟨i,hi⟩ := ((mem_ofBands d hn).mp V.property).resolve_right
    (fun h => h.elim hne hV)
  obtain ⟨hm,_,ha⟩ := (shifted_cell hc d hne).mp hi
  obtain ⟨R,hr⟩ := child_exists (d := d) hc hm ((d.positive i).trans_le ha)
  have sub : R.P ⊆ P.val := by
    intro u hu
    obtain ⟨U,hU,h⟩ := R.children_cover hu
    exact above_child d hn R hr hU P.property hlt h
  have neq : V.val ≠ R.P := by
    intro he
    exact R.not_lower le_rfl (he ▸ (R.mem_children.mp hr).1)
  have lt : V.val ⊂ R.P := lt_of_le_of_ne (R.mem_children.mp hr).2 neq
  let A : (ofBands d hn).Node := ⟨R.P,(mem_ofBands d hn).mpr (.inl ⟨_,R.upper⟩)⟩
  have eq : R.P = P.val := by
    by_contra he
    exact ((ofBands d hn).mem_children.mp hv).2 A lt (lt_of_le_of_ne sub (fun hh => he (congrArg Subtype.val hh)))
  exact (child_info hc R hr).2.trans (((region_birth hc R (eq.trans_ne hP)).2).symm.trans
    (congrArg (birth hc d.u) eq))

local notation "𝔽" => ofBands d hn
local notation "D" => cellOf hn C W j b
local notation "f" => cutoffOf hn C W root j b

def lost (i : ℕ) : ℝ :=
  stepLoss hn C L hc hK (T := T) W root j b i * min 1 (max 0 (f i))

theorem reached_free (hcl : ¬ Cleared C root j) (i : ℕ) :
    root ∉ (D i).val := by
  intro h
  have hr : root ∈ sideOf (adjOf C j) b :=
    Family.freeSeq_le (w := W j b) (sideNode hn (adjOf C j) b) i h
  apply hcl
  cases b
  · exact .inl hr
  exact .inr hr

include hx in
theorem positive_node (hcl : ¬ Cleared C root j) {i : ℕ} (hi : 0 < f i) :
    ¬ ∃ v, (D i).val = {v} := by
  have he := hi.trans_le (chainMin_le (aOf hn C W root j b) (le_refl i))
  have hr := reached_free hn C W root j b hcl i
  unfold aOf at he
  rw [cutSum_splitPoint_lift root _ hr] at he
  rintro ⟨v,hv⟩
  rw [hv,hx.2.1 v] at he
  norm_num at he

local notation "m" => Finset.card (sideOf (adjOf C j) b)
local notation "ℓ" => lost hn C L hc hK (T := T) W root j b

theorem continuation_price (hcl : ¬ Cleared C root j) (i : ℕ)
    (hnz : suffixMass m ℓ (i+1) ≠ 0) :
    arrival hc d.u (D (i+1)).val = birth hc d.u (D i).val := by
  have hp : 0 < f (i+1) := by
    by_contra! hz
    apply hnz
    refine sum_eq_zero fun k hk => ?_
    clear hk
    split
    · rename_i h
      have hle : f k ≤ f (i+1) := by
        unfold cutoffOf
        clear hnz
        induction k, h using Nat.le_induction with
        | base => exact le_rfl
        | succ k _ ih => exact (min_le_left _ _).trans ih
      rw [lost,max_eq_left (hle.trans hz),min_eq_right zero_le_one,mul_zero]
    exact rfl
  have hni := positive_node (hx := hx) hn C W root j b hcl
    (show 0 < f i from hp.trans_le (min_le_left _ _))
  have ht := positive_node (hx := hx) hn C W root j b hcl hp
  obtain ⟨u,hu⟩ := (𝔽).ne _ (D i).property
  obtain ⟨q,hq,_⟩ := (𝔽).point_child hu (fun he => hni ⟨u,he⟩)
  have hchild : D (i+1) ∈ (𝔽).children (D i) := by
    unfold cellOf
    rw [Family.freeSeq_succ]
    exact Family.freeNext_child ⟨q,hq⟩
  have hr := reached_free hn C W root j b hcl i
  exact child_price hn hc hchild (fun h => hr (h.symm ▸ mem_univ root)) ht

end Reservations.Laminar.HeadT1
