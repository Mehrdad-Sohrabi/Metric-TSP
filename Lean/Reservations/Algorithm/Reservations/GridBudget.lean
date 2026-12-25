import Reservations.GridLink
import Reservations.Accounting

/-!
# The eight-weight inequality from Kruskal components
Each level pays the proper-cell excess, two at a proper root cell and
twice the expensive internal mass. The level weights are nonnegative.
-/
noncomputable section
namespace Reservations.Grid
open TSPGap RecursiveTSP.Price Column Finset Classical
set_option maxHeartbeats 1200000

theorem accumulated_nn {s : ℝ} (hs : s ∈ Set.Ioo (1:ℝ) (mu:ℝ))
    {b : ℝ} (hb : 0 ≤ b) : 0 ≤ accumulated s b := by
  have mp := one_pos.trans mu_gt
  have sp := one_pos.trans hs.1
  have rp := one_pos.trans_le (reduced_bounds b).1
  have den := sub_pos.mpr ((div_lt_one mp).mpr mu_gt)
  unfold accumulated gridStep phase
  split_ifs <;> positivity

theorem accumulated_mono {s : ℝ} (hs : s ∈ Set.Ioo (1:ℝ) (mu:ℝ))
    {a b : ℝ} (ha : 0 ≤ a) (hle : a ≤ b) : accumulated s a ≤ accumulated s b := by
  rcases ha.eq_or_lt with h|h
  · rw [← h]
    simpa only [accumulated,zero_mul] using accumulated_nn hs (ha.trans hle)
  have mp := one_pos.trans mu_gt
  have sp := one_pos.trans hs.1
  have den := sub_pos.mpr ((div_lt_one mp).mpr mu_gt)
  obtain ⟨i,ei,li,_⟩ := predecessor h hs
  obtain ⟨j,ej,_,uj⟩ := predecessor (h.trans_le hle) hs
  have hij : i ≤ j := by
    by_contra! h'
    have hji : j+1 ≤ i := by omega
    have le := mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ mu_gt.le hji) sp.le
    exact uj.not_ge ((le.trans li).trans hle)
  unfold accumulated gridStep
  rw [← mul_div_assoc, ← mul_div_assoc, ei, ej]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ mu_gt.le hij) sp.le) den.le

variable {n : ℕ} {c x : Vec n}

theorem jump_nn (hc : IsMetric c) {s : ℝ} (hs : s ∈ Set.Ioo (1:ℝ) (mu:ℝ))
    {t : ℝ} (ht : t ∈ levels c) : 0 ≤ jump (width hc) (accumulated s) t := by
  obtain ⟨nn,eq⟩ := (hasWidth hc).choose_spec
  have wt : width hc t ≤ t := by
    have h := single_le_sum (s := levels c)
      (f := fun a => if a ≤ t then width hc a else 0)
      (fun a ha => by split_ifs; exact nn a ha; exact le_rfl) ht
    rw [ite_eq_left le_rfl] at h
    exact h.trans_eq (eq t ht)
  exact sub_nonneg.mpr (accumulated_mono hs (sub_nonneg.mpr wt) (sub_le_self _ (nn t ht)))

def excess (x : Vec n) (S : Finset (Fin n)) := if S = univ then 0 else cutSum x S - 2
def rootFee (r : Fin n) (S : Finset (Fin n)) : ℝ := if r ∈ S ∧ S ≠ univ then 2 else 0

theorem root_split (x : Vec n) (r : Fin n) (S : Finset (Fin n)) :
    cellCharge x r S = excess x S + rootFee r S := by
  by_cases h : S = univ
  · subst S
    simp [cellCharge,excess,rootFee,cutSum,cutEdges]
  · by_cases hr : r ∈ S <;> simp [cellCharge,excess,rootFee,h,hr]

def cells (c x : Vec n) (t : ℝ) := ∑ C : (edgeGraph (low c t)).ConnectedComponent,
  excess x (compVerts C)
def roots (c : Vec n) (r : Fin n) (t : ℝ) := ∑ C : (edgeGraph (low c t)).ConnectedComponent,
  rootFee r (compVerts C)
def inside (c x : Vec n) (t : ℝ) := 2 * ∑ e ∈ withinCells (low c t) \ low c t, x e

theorem level_decomposition (c : Vec n) (hx : x ∈ subtourLP n) (r : Fin n) (t : ℝ) :
    2*defect c x t = cells c x t + roots c r t + inside c x t := by
  rw [threshold_defect hx r]
  simp only [root_split,sum_add_distrib, cells, roots, inside]
  ring

def chargeTotal (hc : IsMetric c) (s : ℝ) (f : ℝ → ℝ) :=
  ∑ t ∈ levels c, jump (width hc) (accumulated s) t * f t

theorem decomposition (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (unit : lpCost c x = 1) {T : Finset (Label n)} (ht : IsKruskal (-c) T)
    (r : Fin n) (s : ℝ) :
    2*(metricData hn hc hx unit ht).H s =
      chargeTotal hc s (cells c x)+chargeTotal hc s (roots c r)+chargeTotal hc s (inside c x) := by
  let f := fun b => gridStep (mu:ℝ) (reduced b) s
  change 2*(∑ i, charge hc (defect c x) i * f (endpoints hc i)) = _
  rw [charge_transform]
  unfold chargeTotal
  rw [Finset.mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  change 2*(jump (width hc) (accumulated s) t * defect c x t) = _
  rw [mul_left_comm,level_decomposition c hx r t]
  ring

structure Allocation (hc : IsMetric c) (x : Vec n) (r : Fin n) (s : ℝ) (w : Weights) : Prop where
  excesses : w.e0+w.e1+w.e2+w.e3+w.removed+w.gap ≤ chargeTotal hc s (cells c x)
  root : w.root ≤ chargeTotal hc s (roots c r)
  internal : w.internal ≤ chargeTotal hc s (inside c x)

theorem Allocation.budget (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (unit : lpCost c x = 1) {T : Finset (Label n)} (ht : IsKruskal (-c) T)
    {r : Fin n} {s : ℝ} {w : Weights} (a : Allocation hc x r s w) :
    w.sum ≤ 2*(metricData hn hc hx unit ht).H s := by
  rw [decomposition hn hc hx unit ht r]
  unfold Weights.sum
  linarith only [a.excesses,a.root,a.internal]

end Reservations.Grid
