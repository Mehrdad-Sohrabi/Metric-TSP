import Reservations.Allocation
import Reservations.PairBudget

/-!
# The truncated excess, signed residual and remaining-child ledger

Every capped excess is calculated on the same cells as the corresponding
uncapped excess. Removed cells are split from remaining cells only after
the uncapped prices and the coverage of intermediate levels have been fixed.
-/
noncomputable section
namespace Reservations.Grid
open Finset TSPGap RecursiveTSP.Price Column
open scoped Classical
set_option maxHeartbeats 1800000
variable {n : ℕ} {c x : Vec n} {s : ℝ}

def capped (x : Vec n) (U : Finset (Fin n)) := min (excess x U) (hp:ℝ)
def Ecap (hc : IsMetric c) (x : Vec n) (s : ℝ) :=
  ∑ U ∈ members c, arrival hc s U * capped x U
def Ucap (hc : IsMetric c) (x : Vec n) (s : ℝ) :=
  ∑ U ∈ members c, skipped hc s U * capped x U

theorem cap_full (x : Vec n) : capped x univ = 0 := by
  have h : 0 ≤ (hp:ℝ) := by exact_mod_cast domainChecks.1.le
  simp [capped,excess,h]

theorem ucap_le (hc : IsMetric c) (x : Vec n) (hs : s ∈ Set.Ioo (1:ℝ) (mu:ℝ)) :
    Ucap hc x s ≤ skippedExcess hc x s :=
  sum_le_sum fun _ h => mul_le_mul_of_nonneg_left (min_le_left _ _) (prices_nn hc hs h).2.2.1

theorem truncation_sum (hc : IsMetric c) (x : Vec n)
    (hs : s ∈ Set.Ioo (1:ℝ) (mu:ℝ)) :
    chargeTotal hc s (truncatedAt c x) = Ecap hc x s + Ucap hc x s := by
  have ht : truncatedAt c x = fun t =>
      ∑ C : (edgeGraph (low c t)).ConnectedComponent, capped x (compVerts C) := by
    funext t
    unfold truncatedAt
    refine sum_congr rfl fun C _ => ?_
    by_cases h : compVerts C = univ
    · simp [h,cap_full]
    · simp [h,capped,excess]
  rw [ht,cell_sum hc s _ (cap_full x),Ecap,Ucap,← sum_add_distrib]
  refine sum_congr rfl fun U h => ?_
  rw [← add_mul,life_price hc hs h]
  rfl

def windowCost (s t : ℝ) := t*window (mu:ℝ) (reduced t) (u:ℝ) s

def Icap (hc : IsMetric c) (x : Vec n) (s : ℝ) :=
  ∑ t ∈ levels c, jump (width hc) (windowCost s) t * truncatedAt c x t

theorem exact_residual (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (unit : lpCost c x = 1) {T : Finset (Label n)} (ht : IsKruskal (-c) T)
    (hs : s ∈ Set.Ioo (1:ℝ) (mu:ℝ)) :
    (metricData hn hc hx unit ht).residual s =
      PairBudget.residual (Icap hc x s) (Ecap hc x s) (Ucap hc x s) := by
  let V := fun t => window (mu:ℝ) (reduced t) (u:ℝ) s
  let W := fun t => gridStep (mu:ℝ) (reduced t) s
  let C := charge hc (truncatedAt c x)
  change ((P:ℝ)-3.74)/2 * (∑ i, C i * (V (endpoints hc i) - (Lminus:ℝ)*W (endpoints hc i))) = _
  have hi : (∑ i, C i * V (endpoints hc i)) = Icap hc x s := charge_transform hc _ V
  have hj : (∑ i, C i * W (endpoints hc i)) = Ecap hc x s + Ucap hc x s :=
    (charge_transform hc (truncatedAt c x) W).trans (truncation_sum hc x hs)
  have e : (A:ℝ) = ((P:ℝ)-3.74)*Lminus/2 := by unfold A; push_cast; norm_num
  simp_rw [mul_sub,mul_left_comm (C _) (Lminus:ℝ)]
  rw [sum_sub_distrib,← mul_sum,hi,hj,PairBudget.residual,e,PairBudget.M]
  ring

def active (hc : IsMetric c) (s : ℝ) (R : Removed n) :=
  (members c).filter fun U => U ∉ R ∧ 0 < arrival hc s U

theorem active_sum (hc : IsMetric c) (hs : s ∈ Set.Ioo (1:ℝ) (mu:ℝ))
    (R : Removed n) (f : Finset (Fin n) → ℝ) :
    (∑ U ∈ active hc s R, arrival hc s U * f U) +
      (∑ U ∈ (members c) ∩ R, arrival hc s U * f U) =
      ∑ U ∈ members c, arrival hc s U * f U := by
  rw [active,← filter_mem_eq_inter,sum_filter,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun U h => ?_
  by_cases hR : U ∈ R
  · simp [hR]
  by_cases hp : 0 < arrival hc s U
  · simp [hR,hp]
  have h0 := le_antisymm (le_of_not_gt hp) (prices_nn hc hs h).1
  simp [h0]

theorem remaining_eq (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (hs : s ∈ Set.Ioo (1:ℝ) (mu:ℝ)) (r : Fin n) (R : Removed n) :
    (∑ U ∈ active hc s R, arrival hc s U * excess x U) =
      Collection.We (weights hc hx hs r R) := by
  have h : group hc x s R 4 =
      ∑ U ∈ (members c) ∩ R, arrival hc s U * excess x U := by
    unfold group
    rw [← filter_mem_eq_inter,sum_filter]
    refine sum_congr rfl fun U _ => ?_
    by_cases hr : U ∈ R
    · simp [category,hr]
    simp only [category,hr,ite_false]
    split_ifs <;> first | rfl | contradiction
  have he := active_sum hc hs R (excess x)
  have eq := all_excess hc hx hs r R
  unfold Collection.allExcess at eq
  change Collection.We (weights hc hx hs r R) + group hc x s R 4 = _ at eq
  rw [h] at eq
  exact add_right_cancel (he.trans eq.symm)

def bill (hc : IsMetric c) (s : ℝ) (R : Removed n) (amount : Finset (Fin n) → ℝ) :=
  ∑ U ∈ active hc s R, arrival hc s U*amount U

def keepCap (hc : IsMetric c) (x : Vec n) (s : ℝ) (R : Removed n) :=
  bill hc s R (capped x)
def removedCap (hc : IsMetric c) (x : Vec n) (s : ℝ) (R : Removed n) :=
  ∑ U ∈ (members c) ∩ R, arrival hc s U * capped x U

def adjusted (x : Vec n) (amount : Finset (Fin n) → ℝ) (U : Finset (Fin n)) :=
  amount U - (A:ℝ)*capped x U - (omega:ℝ)*excess x U

theorem reindex_sum {α : Type} (S : Finset α) (f : α → ℝ) :
    let e := (Fintype.equivFin ↥S).symm
    (∑ i, f (e i).val) = ∑ a ∈ S, f a := by
  intro e
  exact (Equiv.sum_comp e (fun a => f a.val)).trans (sum_coe_sort S f)

theorem child_prices (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (hs : s ∈ Set.Ioo (1:ℝ) (mu:ℝ)) (r : Fin n) (R : Removed n)
    (amount : Finset (Fin n) → ℝ)
    (major : ∀ U ∈ active hc s R, Envelope.Majorized (excess x U) (adjusted x amount U)) :
    Nonempty (Collection.Children (weights hc hx hs r R)
        (bill hc s R amount - (A:ℝ)*keepCap hc x s R)) := by
  let S := active hc s R
  let e := (Fintype.equivFin ↥S).symm
  refine ⟨⟨_,fun i => excess x (e i).val,fun i => arrival hc s (e i).val,
    fun i => adjusted x amount (e i).val,
    fun i => (prices_nn hc hs (mem_filter.mp (e i).property).1).1,
    fun i => major _ (e i).property,?_,?_⟩⟩
  · exact (reindex_sum S (fun U => arrival hc s U * excess x U)).trans
      (remaining_eq hc hx hs r R)
  · have eq := reindex_sum S (fun U => arrival hc s U * adjusted x amount U)
    change (∑ i, arrival hc s (e i).val * adjusted x amount (e i).val) =
       (∑ U ∈ active hc s R, arrival hc s U * adjusted x amount U) at eq
    rw [eq,← remaining_eq hc hx hs r R,keepCap,bill,bill,mul_sum,mul_sum,← sum_sub_distrib,
      ← sum_add_distrib]
    refine sum_le_sum fun U _ => ?_
    unfold adjusted
    exact le_of_eq (by ring)

end Reservations.Grid
