import Reservations.HeadT1Continuation
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# The expected amounts L_D and Q_D of Eq. head:chain
Every part of an uncleared direction charged at D enters the cut of D.
This bound uses the original link portions and the common threshold.
-/
noncomputable section
namespace Reservations.Laminar.HeadT1
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins Column
open scoped Classical
set_option maxHeartbeats 4000000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
variable (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)
  (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin n) → ℝ) (root : Fin n)
  (j : Fin (Fintype.card C.Edge)) (b : Bool)
  (A : (ofBands d hn).Node)

local notation "D" => cellOf hn C W j b
local notation "m" => Finset.card (sideOf (adjOf C j) b)
local notation "ℓ" => lost hn C L hc hK (T := T) W root j b
local notation "𝔽" => ofBands d hn

theorem excess_nonneg (x : Vec n) (hx : x ∈ subtourLP n) (U : Finset (Fin n)) (hu : U.Nonempty) :
    0 ≤ Grid.excess x U := by
  unfold Grid.excess
  split
  · exact le_rfl
  rename_i hn
  exact sub_nonneg.mpr (hx.2.2 _ hu hn)

theorem entered_le (hcl : ¬ Cleared C root j) (i : ℕ) :
    suffixMass m ℓ i ≤
      linkOut C L hc hK (T := T) j (D i).val (D i).val *
        Child.distribution (Grid.excess x (D i).val) := by
  let M := fun k => massIn (adjOf C j) (clearedPor (T := T) C L hc hK root j)
    root b (D k).val
  have hm : ∀ k, 0 ≤ M k := fun k => massIn_nonneg _
    (clearedPor_nn C L hc hK (T := T) root j) root b _
  have hf := HeadPole.F_nn (excess_nonneg x hx (D i).val ((𝔽).ne _ (D i).property))
  have hopp := (sideOf_disjoint (adjOf C j) b).mono_left (cellOf_sub hn C W j b i)
  have ho : M i ≤ linkOut C L hc hK (T := T) j (D i).val (D i).val :=
    massIn_le_out _ (clearedPor_le C L hc hK root j)
      (fun e => ((C.fullPrescription T).links L hc hK).nn _ e) root b _ hopp
  refine (suffix_le hf hm ?_).trans (mul_le_mul_of_nonneg_right ho hf)
  intro k hk
  exact mul_le_mul_of_nonneg_left (reach_le (hx := hx) hn C W root j b hcl hk)
    (stepLoss_nonneg hn C L hc hK (T := T) W root j b k)

def enters : ℝ :=
  ∑ i ∈ range m, if D i = A then suffixMass m ℓ i else 0

theorem enters_le (hcl : ¬ Cleared C root j) (ha : ((𝔽).children A).Nonempty) :
    enters hn C L hc hK (T := T) W root j b A ≤
      if ∃ i ∈ range m, D i = A then
        linkOut C L hc hK (T := T) j A.val A.val * Child.distribution (Grid.excess x A.val)
      else 0 := by
  unfold enters
  split
  · rename_i hex
    obtain ⟨i,hi,he⟩ := hex
    rw [sum_eq_single_of_mem i hi,ite_eq_left he]
    · have h := entered_le hn C L hc hK (T := T) W root j b hcl i
      rwa [he] at h
    intro k _ hk
    refine ite_eq_right (fun hit => hk ?_)
    have hch : ((𝔽).children (D i)).Nonempty := by rw [he]; exact ha
    exact Family.freeSeq_inj hch (hit.trans he.symm)
  rename_i hn'
  exact le_of_eq (sum_eq_zero fun i hi => ite_eq_right (fun hit => hn' ⟨i,hi,hit⟩))

def traffic : ℝ :=
  ∑ a : Fin (Fintype.card C.Edge), if Cleared C root a then 0 else
    ∑ side : Bool, enters hn C L hc hK (T := T) W root a side A

theorem traffic_le (ha : ((𝔽).children A).Nonempty) (hu : A.val ≠ univ) :
    traffic hn C L hc hK (T := T) W root A ≤
      (2+Grid.excess x A.val) * Child.distribution (Grid.excess x A.val) := by
  have hf := HeadPole.F_nn (excess_nonneg x hx A.val ((𝔽).ne _ A.property))
  have h := sum_linkOut_le C L hc hK (T := T) A.val A.val
  rw [outMass_self] at h
  have hv : 2+Grid.excess x A.val = cutSum x A.val := by
    rw [Grid.excess,ite_eq_right hu]
    ring
  rw [hv]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h hf)
  rw [sum_mul]
  refine sum_le_sum fun a _ => ?_
  have hn' := mul_nonneg (linkOut_nonneg C L hc hK (T := T) a A.val A.val) hf
  split
  · exact hn'
  rename_i hcl
  refine (sum_le_sum fun side _ => enters_le hn C L hc hK W root a side A hcl ha).trans ?_
  rw [Fintype.sum_bool]
  split
  · rename_i ht
    have hfalse : ¬ ∃ k ∈ range (sideOf (adjOf C a) false).card,
        cellOf hn C W a false k = A := fun he => onChain_unique hn C W a A ⟨ht,he⟩
    rw [ite_eq_right hfalse,add_zero]
  rw [zero_add]
  split
  · exact le_rfl
  exact hn'

end Reservations.Laminar.HeadT1
#print axioms Reservations.Laminar.HeadT1.traffic_le
