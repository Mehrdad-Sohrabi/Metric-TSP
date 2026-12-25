import Reservations.HeadT1Root
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# The probability of reaching a cell along the whole discarded chain

For a loss at depth k, each of the first k+1 cells must be discarded.
The threshold is shared by the chain. Its cutoff is therefore the
minimum of all their scaled excesses. This is the event required for
pricing continuations at their destination in Eq. head:chain.
-/
noncomputable section
namespace Reservations.Laminar
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open scoped Classical
set_option maxHeartbeats 4200000

def chainMin (a : ℕ → ℝ) : ℕ → ℝ
| 0 => a 0
| k+1 => min (chainMin a k) (a (k+1))

theorem lt_chainMin {a : ℕ → ℝ} {z : ℝ} {k : ℕ} (h : ∀ i ≤ k, z < a i) : z < chainMin a k := by
  induction k with
  | zero => exact h 0 le_rfl
  | succ k ih => exact lt_min (ih (fun i hi => h i (Nat.le_succ_of_le hi))) (h _ le_rfl)

theorem chainMin_le (a : ℕ → ℝ) {i k : ℕ} (hi : i ≤ k) : chainMin a k ≤ a i := by
  induction k with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact le_rfl
  | succ k ih =>
    rw [chainMin]
    rcases (Nat.le_succ_iff.mp hi) with h|h
    · exact (min_le_left _ _).trans (ih h)
    · rw [h]; exact min_le_right _ _

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}

variable (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)

def cutoffOf (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin n) → ℝ) (root : Fin n)
    (j : Fin (Fintype.card C.Edge)) (b : Bool) (k : ℕ) :=
  chainMin (aOf hn C W root j b) k

def prefixMajorant (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin n) → ℝ) (root : Fin n)
    (j : Fin (Fintype.card C.Edge)) (b : Bool) (z : ℝ) : ℝ :=
  if Cleared C root j then
    ((C.fullPrescription T).links L hc hK).s (Fin.castAdd _ j) *
      ((C.fullPrescription T).links L hc hK).ledger.m (Fin.castAdd _ j)
  else
    ((C.fullPrescription T).links L hc hK).s (Fin.castAdd _ j) *
      ((((C.fullPrescription T).links L hc hK).ledger.m (Fin.castAdd _ j) -
        massIn (adjOf C j) (clearedPor (T := T) C L hc hK root j) root b (sideOf (adjOf C j) b)) +
      ∑ k ∈ range (sideOf (adjOf C j) b).card,
        stepLoss hn C L hc hK (T := T) W root j b k *
          (if z < cutoffOf hn C W root j b k then 1 else 0))

/-- The average bound of one direction: each step loss weighted by `min(1, max(0, cutoffOf k))`. -/
def prefixBound (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin n) → ℝ) (root : Fin n)
    (j : Fin (Fintype.card C.Edge)) (b : Bool) : ℝ :=
  if Cleared C root j then
    ((C.fullPrescription T).links L hc hK).s (Fin.castAdd _ j) *
      ((C.fullPrescription T).links L hc hK).ledger.m (Fin.castAdd _ j)
  else
    ((C.fullPrescription T).links L hc hK).s (Fin.castAdd _ j) *
      ((((C.fullPrescription T).links L hc hK).ledger.m (Fin.castAdd _ j) -
        massIn (adjOf C j) (clearedPor (T := T) C L hc hK root j) root b (sideOf (adjOf C j) b)) +
      ∑ k ∈ range (sideOf (adjOf C j) b).card,
        stepLoss hn C L hc hK (T := T) W root j b k * min 1 (max 0 (cutoffOf hn C W root j b k)))

/-- The pointwise majorant: the sum over all paid directions. -/
def prefixTotal (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin n) → ℝ) (root : Fin n)
    (z : ℝ) : ℝ :=
  ∑ j : Fin (Fintype.card C.Edge), ∑ b : Bool, prefixMajorant hn C L hc hK (T := T) W root j b z

/-- **The explicit average of `C_r + L`.** -/
def prefixCost (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin n) → ℝ) (root : Fin n) : ℝ :=
  ∑ j : Fin (Fintype.card C.Edge), ∑ b : Bool, prefixBound hn C L hc hK (T := T) W root j b

/-- **The loss majorant is dominated pointwise.** -/
theorem chainLoss_le_prefixTotal (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin n) → ℝ)
    (root : Fin n) (z : ℝ) :
    chainLoss hn C L hc hK (T := T) (initKeep x root (Retention.eta z)) W root ≤
      prefixTotal hn C L hc hK (T := T) W root z := by
  unfold chainLoss prefixTotal
  refine sum_le_sum fun j _ => sum_le_sum fun b _ => ?_
  unfold prefixMajorant
  have hs := ((C.fullPrescription T).links L hc hK).pos (Fin.castAdd (zeroEdges c T).card j)
  by_cases hcl : Cleared C root j
  · rw [ite_eq_left hcl]
    have h0 : massIn (adjOf C j) (clearedPor (T := T) C L hc hK root j) root b
        (starW hn (keep := initKeep x root (Retention.eta z)) (adjOf C j) (W j b) b).val = 0 := by
      unfold massIn clearedPor clearAt
      simp [show root ∈ (adjOf C j).U ∨ root ∈ (adjOf C j).V from hcl]
    rw [h0,sub_zero]
  · rw [ite_eq_right hcl]
    refine mul_le_mul_of_nonneg_left ?_ hs
    have htel := Family.chain_telescope (keep := initKeep x root (Retention.eta z)) (w := W j b)
      (initKeep_single x root _) (sideNode hn (adjOf C j) b)
      (fun E => massIn (adjOf C j) (clearedPor (T := T) C L hc hK root j) root b E)
    have hstar : (starW hn (keep := initKeep x root (Retention.eta z)) (adjOf C j) (W j b) b) =
        (ofBands d hn).chain (initKeep x root (Retention.eta z)) (W j b) (sideNode hn (adjOf C j) b) :=
      rfl
    rw [hstar]
    have hcard : (sideNode hn (adjOf C j) b).val.card = (sideOf (adjOf C j) b).card := rfl
    rw [hcard] at htel
    have hside : (sideNode hn (adjOf C j) b).val = sideOf (adjOf C j) b := rfl
    rw [hside] at htel
    have hroot : root ∉ sideOf (adjOf C j) b := by
      intro h
      apply hcl
      cases b
      · exact .inl h
      · exact .inr h
    have hstep : ∀ k ∈ range (sideOf (adjOf C j) b).card,
        (if (∀ i ≤ k, ¬ initKeep x root (Retention.eta z) ((ofBands d hn).freeSeq (W j b)
          (sideNode hn (adjOf C j) b) i).val) then
          massIn (adjOf C j) (clearedPor (T := T) C L hc hK root j) root b
            ((ofBands d hn).freeSeq (W j b) (sideNode hn (adjOf C j) b) k).val -
          massIn (adjOf C j) (clearedPor (T := T) C L hc hK root j) root b
            ((ofBands d hn).freeSeq (W j b) (sideNode hn (adjOf C j) b) (k+1)).val else 0) ≤
        stepLoss hn C L hc hK (T := T) W root j b k *
          (if z < cutoffOf hn C W root j b k then 1 else 0) := by
      intro k _
      by_cases hev : ∀ i ≤ k, ¬ initKeep x root (Retention.eta z) ((ofBands d hn).freeSeq (W j b)
          (sideNode hn (adjOf C j) b) i).val
      · rw [ite_eq_left hev]
        have hlt : z < cutoffOf hn C W root j b k := by
          apply lt_chainMin
          intro i hi
          have hsub : ((ofBands d hn).freeSeq (W j b) (sideNode hn (adjOf C j) b) i).val ⊆
              sideOf (adjOf C j) b :=
            Family.freeSeq_le (w := W j b) (sideNode hn (adjOf C j) b) i
          exact not_initKeep_lt (hev i hi) (fun h => hroot (hsub h))
        rw [ite_eq_left hlt,mul_one]
        rfl
      · rw [ite_eq_right hev]
        exact mul_nonneg (stepLoss_nonneg hn C L hc hK (T := T) W root j b k)
          (by split_ifs <;> norm_num)
    have := sum_le_sum hstep
    linarith

theorem prefixMajorant_integrable (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin n) → ℝ)
    (root : Fin n) (j : Fin (Fintype.card C.Edge)) (b : Bool) :
    IntervalIntegrable (prefixMajorant hn C L hc hK (T := T) W root j b) MeasureTheory.volume 0 1 := by
  unfold prefixMajorant
  by_cases hcl : Cleared C root j
  · simp only [hcl,ite_true]
    exact intervalIntegrable_const
  · simp only [hcl,ite_false]
    refine (intervalIntegrable_const.add ?_).const_mul _
    have := IntervalIntegrable.sum (range (sideOf (adjOf C j) b).card) fun k _ =>
      (stepFn_integrable (cutoffOf hn C W root j b k)).const_mul (stepLoss hn C L hc hK (T := T) W root j b k)
    convert this using 1
    funext z
    simp [Finset.sum_apply]

theorem prefixMajorant_integral_le (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin n) → ℝ)
    (root : Fin n) (j : Fin (Fintype.card C.Edge)) (b : Bool) :
    (∫ z in (0:ℝ)..1, prefixMajorant hn C L hc hK (T := T) W root j b z) ≤
      prefixBound hn C L hc hK (T := T) W root j b := by
  unfold prefixMajorant prefixBound
  by_cases hcl : Cleared C root j
  · simp only [hcl,ite_true]
    rw [intervalIntegral.integral_const,sub_zero,one_smul]
  · simp only [hcl,ite_false]
    have hs := ((C.fullPrescription T).links L hc hK).pos (Fin.castAdd (zeroEdges c T).card j)
    have hsum : IntervalIntegrable (fun z => ∑ k ∈ range (sideOf (adjOf C j) b).card,
        stepLoss hn C L hc hK (T := T) W root j b k * (if z < cutoffOf hn C W root j b k then (1:ℝ) else 0))
        MeasureTheory.volume 0 1 := by
      have := IntervalIntegrable.sum (range (sideOf (adjOf C j) b).card) fun k _ =>
        (stepFn_integrable (cutoffOf hn C W root j b k)).const_mul
          (stepLoss hn C L hc hK (T := T) W root j b k)
      convert this using 1
      funext z
      simp [Finset.sum_apply]
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add intervalIntegrable_const hsum,
      intervalIntegral.integral_const,sub_zero,one_smul,
      intervalIntegral.integral_finsetSum fun k _ =>
        (stepFn_integrable (cutoffOf hn C W root j b k)).const_mul
          (stepLoss hn C L hc hK (T := T) W root j b k)]
    refine mul_le_mul_of_nonneg_left (add_le_add le_rfl (sum_le_sum fun k _ => ?_)) hs
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left (step_integral_le _) (stepLoss_nonneg hn C L hc hK (T := T) W root j b k)

theorem prefixTotal_integrable (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin n) → ℝ)
    (root : Fin n) :
    IntervalIntegrable (prefixTotal hn C L hc hK (T := T) W root) MeasureTheory.volume 0 1 := by
  have h2 : ∀ j : Fin (Fintype.card C.Edge), IntervalIntegrable
      (fun z => ∑ b : Bool, prefixMajorant hn C L hc hK (T := T) W root j b z) MeasureTheory.volume 0 1 := by
    intro j
    have := IntervalIntegrable.sum (univ : Finset Bool) fun b _ =>
      prefixMajorant_integrable hn C L hc hK (T := T) W root j b
    convert this using 1
    funext z
    simp [Finset.sum_apply]
  have := IntervalIntegrable.sum (univ : Finset (Fin (Fintype.card C.Edge))) fun j _ => h2 j
  unfold prefixTotal
  convert this using 1
  funext z
  simp [Finset.sum_apply]

/-- **The average of the majorant is at most the explicit bound.** -/
theorem prefixTotal_integral_le (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin n) → ℝ)
    (root : Fin n) :
    (∫ z in (0:ℝ)..1, prefixTotal hn C L hc hK (T := T) W root z) ≤
      prefixCost hn C L hc hK (T := T) W root := by
  unfold prefixTotal prefixCost
  have h2 : ∀ j : Fin (Fintype.card C.Edge), IntervalIntegrable
      (fun z => ∑ b : Bool, prefixMajorant hn C L hc hK (T := T) W root j b z) MeasureTheory.volume 0 1 := by
    intro j
    have := IntervalIntegrable.sum (univ : Finset Bool) fun b _ =>
      prefixMajorant_integrable hn C L hc hK (T := T) W root j b
    convert this using 1
    funext z
    simp [Finset.sum_apply]
  rw [intervalIntegral.integral_finsetSum fun j _ => h2 j]
  refine sum_le_sum fun j _ => ?_
  rw [intervalIntegral.integral_finsetSum fun b _ => prefixMajorant_integrable hn C L hc hK (T := T) W root j b]
  exact sum_le_sum fun b _ => prefixMajorant_integral_le hn C L hc hK (T := T) W root j b

theorem paperNeedBound_reached (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (root : Fin n)
    (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin n) → ℝ) :
    PaperNeedBound hn C L hc hK hn2 hT root (prefixCost hn C L hc hK (T := T) W root +
      ∑ U ∈ univ.image (paperTail C (T := T)),
        sigmaPos C L hc hK root (portionAt (T := T) C L hc hK) U *
          HeadT1.restore (cutSum (splitPoint x root) U - 2)) := by
  have h := paperNeedBound_explicit_tight hn C L hc hK hn2 hT root (prefixTotal hn C L hc hK (T := T) W root)
    (prefixTotal_integrable hn C L hc hK (T := T) W root)
    fun z _ => (paperPool_loss_le_chainLoss hn C L hc hK hT root W).trans
      (chainLoss_le_prefixTotal hn C L hc hK (T := T) W root z)
  exact paperNeedBound_mono hn C L hc hK h
    (add_le_add (prefixTotal_integral_le hn C L hc hK (T := T) W root) le_rfl)

def reachedLoss (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin n) → ℝ) (root : Fin n) :
    ℝ :=
  ∑ j : Fin (Fintype.card C.Edge), if Cleared C root j then 0 else
    ∑ b : Bool, ((C.fullPrescription T).links L hc hK).s (Fin.castAdd _ j) *
      ∑ k ∈ range (sideOf (adjOf C j) b).card,
        stepLoss hn C L hc hK (T := T) W root j b k * min 1 (max 0 (cutoffOf hn C W root j b k))

/-- **The average bound is exactly `C_r + L`.** -/
theorem prefixCost_eq (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin n) → ℝ) (root : Fin n) :
    prefixCost hn C L hc hK (T := T) W root =
      clearedTotal C L hc hK (T := T) root + reachedLoss hn C L hc hK (T := T) W root := by
  unfold prefixCost clearedTotal reachedLoss
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases hcl : Cleared C root j
  · rw [ite_eq_left hcl,ite_eq_left hcl,add_zero,Fintype.sum_bool]
    unfold prefixBound
    rw [ite_eq_left hcl,ite_eq_left hcl]
    ring
  · rw [ite_eq_right hcl,ite_eq_right hcl,zero_add]
    refine sum_congr rfl fun b _ => ?_
    unfold prefixBound
    rw [ite_eq_right hcl,massIn_side_eq C L hc hK root j b hcl,sub_self,zero_add]

theorem paperNeedBound_reachedLoss (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (root : Fin n)
    (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin n) → ℝ) :
    PaperNeedBound hn C L hc hK hn2 hT root (clearedTotal C L hc hK (T := T) root +
      reachedLoss hn C L hc hK (T := T) W root +
      ∑ U ∈ univ.image (paperTail C (T := T)),
        sigmaPos C L hc hK root (portionAt (T := T) C L hc hK) U *
          HeadT1.restore (cutSum (splitPoint x root) U - 2)) := by
  rw [← prefixCost_eq]
  exact paperNeedBound_reached hn C L hc hK hn2 hT root W


theorem reachedLoss_le (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin n) → ℝ) (root : Fin n) :
    reachedLoss hn C L hc hK (T := T) W root ≤ discardAverage hn C L hc hK (T := T) W root := by
  unfold reachedLoss discardAverage
  refine sum_le_sum fun j _ => ?_
  split
  · exact le_rfl
  refine sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => ?_)
    (((C.fullPrescription T).links L hc hK).pos _)
  exact mul_le_mul_of_nonneg_left (min_le_min le_rfl (max_le_max le_rfl (chainMin_le _ le_rfl)))
    (stepLoss_nonneg hn C L hc hK W root j b k)

end Reservations.Laminar
