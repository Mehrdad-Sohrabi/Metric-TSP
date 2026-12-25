import Reservations.HeadDropCharges
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Portions that reach and leave a cell unretained
Weights are probabilities of the common threshold reaching every
required ancestor, including the current cell. No direction above a
retained ancestor is counted for the excluded thresholds.
-/
noncomputable section
namespace Reservations.Laminar.HeadT1
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins Column
open scoped Classical
set_option maxHeartbeats 4300000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
variable (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)
  (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin n) → ℝ) (root : Fin n)
  (P : d.Region)
local notation "𝔽" => ofBands d hn
local notation "𝕀" => Fin (Fintype.card C.Edge)
local notation "A" => regionNode hn P
local notation "D" => cellOf hn C W
local notation "F" => cutoffOf hn C W root

def visits (f : 𝕀 → Bool → ℕ → ℝ) : ℝ :=
  ∑ j : 𝕀, if Cleared C root j then 0 else ∑ b : Bool,
    ∑ i ∈ range (sideOf (adjOf C j) b).card,
      if D j b i = A then f j b i * min 1 (max 0 (F j b i)) else 0

theorem visits_le {f g : 𝕀 → Bool → ℕ → ℝ}
    (h : ∀ j b i, ¬ Cleared C root j → D j b i = A → f j b i ≤ g j b i) :
    visits hn C W root P f ≤ visits hn C W root P g := by
  unfold visits
  refine sum_le_sum fun j _ => ?_
  split
  · exact le_rfl
  rename_i hcl
  refine sum_le_sum fun b _ => sum_le_sum fun i _ => ?_
  split
  · rename_i hi
    exact mul_le_mul_of_nonneg_right (h j b i hcl hi) (le_min zero_le_one (le_max_left _ _))
  exact le_rfl

theorem visits_sub (f g : 𝕀 → Bool → ℕ → ℝ) :
    visits hn C W root P (fun j b i => f j b i - g j b i) =
      visits hn C W root P f - visits hn C W root P g := by
  unfold visits
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  split
  · rw [sub_zero]
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  split
  · rw [sub_mul]
  rw [sub_zero]

theorem visits_sum {ι : Type*} (S : Finset ι) (f : ι → 𝕀 → Bool → ℕ → ℝ) :
    visits hn C W root P (fun j b i => ∑ u ∈ S, f u j b i) =
      ∑ u ∈ S, visits hn C W root P (f u) := by
  unfold visits
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : Cleared C root j
  · simp [h]
  simp only [ite_eq_right h]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : D j b i = A
  · simp only [ite_eq_left hi,sum_mul]
  simp [hi]

def shares (j : 𝕀) (b : Bool) (U : Finset (Fin n)) :=
  massIn (adjOf C j) (clearedPor (T := T) C L hc hK root j) root b U

local notation "M" => shares C L hc hK (T := T) root

theorem shares_nn (j : 𝕀) (b : Bool) (U : Finset (Fin n)) : 0 ≤ M j b U :=
  massIn_nonneg _ (clearedPor_nn C L hc hK root j) root b U

def incoming (U : Finset (Fin n)) :=
  visits hn C W root P (fun j b _ => M j b U)

def kept :=
  visits hn C W root P (fun j b i => M j b (D j b (i+1)).val)

theorem incoming_nn (U : Finset (Fin n)) :
    0 ≤ incoming hn C L hc hK (T := T) W root P U := by
  have h := visits_le hn C W root P (f := fun _ _ _ => 0) (g := fun j b _ => M j b U)
    (fun j b _ _ _ => shares_nn C L hc hK root j b U)
  simpa only [incoming,visits,zero_mul,ite_self,sum_const_zero] using h

theorem visits_hit (j : 𝕀) (b : Bool) (i : ℕ) (hi : D j b i = A) :
    Disjoint P.P (sideOf (adjOf C j) (!b)) := by
  have hs := cellOf_sub hn C W j b i
  rw [hi] at hs
  exact (sideOf_disjoint (adjOf C j) b).mono_left hs

theorem visit_direction (U : Finset (Fin n)) (j : 𝕀) (b : Bool) (hcl : ¬ Cleared C root j) :
    (∑ i ∈ range (sideOf (adjOf C j) b).card,
      if D j b i = A then M j b U * min 1 (max 0 (F j b i)) else 0) ≤
      if ∃ i ∈ range (sideOf (adjOf C j) b).card, D j b i = A then
        linkOut C L hc hK (T := T) j P.P U * Child.distribution (Grid.excess x P.P)
      else 0 := by
  split
  · rename_i hex
    obtain ⟨i,hi,he⟩ := hex
    rw [sum_eq_single_of_mem i hi,ite_eq_left he]
    · have hcap : M j b U ≤ linkOut C L hc hK (T := T) j P.P U :=
        massIn_le_out _ (clearedPor_le C L hc hK root j)
          (fun e => ((C.fullPrescription T).links L hc hK).nn _ e) root b _
          (visits_hit hn C W P j b i he)
      have hf := reach_le (hx := hx) hn C W root j b hcl (le_refl i)
      rw [he] at hf
      exact mul_le_mul hcap hf (le_min zero_le_one (le_max_left _ _))
        (linkOut_nonneg C L hc hK j _ _)
    intro k _ hk
    apply ite_eq_right
    intro hit
    have hch : ((𝔽).children (D j b i)).Nonempty := by
      obtain ⟨u,hu⟩ := P.upper.nonempty
      obtain ⟨V,hV,_⟩ := P.children_cover hu
      rw [he]
      exact region_children hn P V hV
    exact hk (Family.freeSeq_inj hch (hit.trans he.symm))
  rename_i hn'
  exact le_of_eq (sum_eq_zero fun i hi => ite_eq_right (fun hit => hn' ⟨i,hi,hit⟩))

theorem incoming_le {U : Finset (Fin n)} (hu : U ∈ P.children) :
    incoming hn C L hc hK (T := T) W root P U ≤ P.outer U * Child.distribution (Grid.excess x P.P) := by
  have hf := HeadPole.F_nn (HeadPole.parent_excess_nn P hx)
  unfold incoming visits
  have h := sum_linkOut_le C L hc hK (T := T) P.P U
  rw [HeadTripod.outMass_outer P (P.mem_children.mp hu).2] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h hf)
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  have hn' := mul_nonneg (linkOut_nonneg C L hc hK (T := T) j P.P U) hf
  split
  · exact hn'
  rename_i hcl
  refine (sum_le_sum fun b _ => visit_direction hn C L hc hK W root P U j b hcl).trans ?_
  rw [Fintype.sum_bool]
  split
  · rename_i ht
    have hfalse : ¬ ∃ k ∈ range (sideOf (adjOf C j) false).card,
        D j false k = A := fun he => onChain_unique hn C W j A ⟨ht,he⟩
    rw [ite_eq_right hfalse,add_zero]
  rw [zero_add]
  split
  · exact le_rfl
  exact hn'

end Reservations.Laminar.HeadT1
