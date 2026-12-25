import Reservations.LossAverage
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# The averaged discarding loss, cell by cell

`discardAverage` (the threshold average of `L`) sums, over the uncleared directions, the losses
at the successive cells of each chain, each weighted by the chance `min(1, max(0, 154·e))` that
the cell is discarded. Regrouped by cell:

* `discardAverage_eq_cells`: `discardAverage W root = ∑_D cellWeight(D) · lossAt(D)`, where
  `lossAt D` is the price-weighted mass that the uncleared directions lose at `D` (first drop and
  second loss together when `W = paperW`).
* `lossAt_nonneg`, `lossAt_root` (only root-free cells carry loss), `cellWeight_mem`.
* `paperNeedBound_cells`, `siteNeedBound_cells`: the need bounds with
  `X = C_r + ∑_D cellWeight(D)·lossAt(D) + ∑_U sigmaPos(U)·restoreBound(e(U))`.
-/
noncomputable section
namespace Reservations.Laminar
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open scoped Classical
set_option maxHeartbeats 4000000

/-- Regrouping a weighted sum by the value of an index map. -/
theorem sum_mul_fiber {ι κ : Type*} [Fintype κ] [DecidableEq κ] (s : Finset ι) (f : ι → κ) (Δ : ι → ℝ)
    (w : κ → ℝ) :
    ∑ i ∈ s, Δ i * w (f i) = ∑ D, w D * ∑ i ∈ s, if f i = D then Δ i else 0 := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (f i)]
  · rw [ite_eq_left rfl,mul_comm]
  · intro D _ hD
    rw [ite_eq_right (Ne.symm hD),mul_zero]
  · intro h
    exact absurd (mem_univ _) h

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}

section Cells
variable (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)

/-- The chance over the threshold that cell `D` is discarded, `min(1, max(0, 154·e(D)))`. -/
def cellWeight (root : Fin n) (D : (ofBands d hn).Node) : ℝ :=
  min 1 (max 0 (154 * (cutSum (splitPoint x root) (Family.lift D.val) - 2)))

theorem cellWeight_mem (root : Fin n) (D : (ofBands d hn).Node) :
    0 ≤ cellWeight hn root D ∧ cellWeight hn root D ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

/-- The mass that direction `(j,b)` loses at cell `D`. -/
def dirLossAt (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin n) → ℝ) (root : Fin n)
    (j : Fin (Fintype.card C.Edge)) (b : Bool) (D : (ofBands d hn).Node) : ℝ :=
  ∑ k ∈ range (sideOf (adjOf C j) b).card,
    if cellOf hn C W j b k = D then stepLoss hn C L hc hK (T := T) W root j b k else 0

/-- **The loss at cell `D`**: the price-weighted mass that the uncleared directions lose at `D`. -/
def lossAt (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin n) → ℝ) (root : Fin n)
    (D : (ofBands d hn).Node) : ℝ :=
  ∑ j : Fin (Fintype.card C.Edge), if Cleared C root j then 0 else
    ∑ b : Bool, ((C.fullPrescription T).links L hc hK).s (Fin.castAdd _ j) *
      dirLossAt hn C L hc hK (T := T) W root j b D

theorem dirLossAt_nonneg (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin n) → ℝ)
    (root : Fin n) (j : Fin (Fintype.card C.Edge)) (b : Bool) (D : (ofBands d hn).Node) :
    0 ≤ dirLossAt hn C L hc hK (T := T) W root j b D :=
  sum_nonneg fun k _ => by
    split_ifs
    · exact stepLoss_nonneg hn C L hc hK (T := T) W root j b k
    · exact le_rfl

theorem lossAt_nonneg (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin n) → ℝ)
    (root : Fin n) (D : (ofBands d hn).Node) : 0 ≤ lossAt hn C L hc hK (T := T) W root D :=
  sum_nonneg fun j _ => by
    split_ifs
    · exact le_rfl
    · exact sum_nonneg fun b _ => mul_nonneg (((C.fullPrescription T).links L hc hK).pos _)
        (dirLossAt_nonneg hn C L hc hK W root j b D)

/-- The cells of a chain lie in its side. -/
theorem cellOf_sub (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin n) → ℝ)
    (j : Fin (Fintype.card C.Edge)) (b : Bool) (k : ℕ) :
    (cellOf hn C W j b k).val ⊆ sideOf (adjOf C j) b :=
  Family.freeSeq_le (w := W j b) (sideNode hn (adjOf C j) b) k

/-- An uncleared direction loses nothing at a cell containing the root. -/
theorem dirLossAt_root (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin n) → ℝ)
    (root : Fin n) (j : Fin (Fintype.card C.Edge)) (b : Bool) (D : (ofBands d hn).Node)
    (hcl : ¬ Cleared C root j) (hr : root ∈ D.val) :
    dirLossAt hn C L hc hK (T := T) W root j b D = 0 := by
  refine sum_eq_zero fun k _ => ite_eq_right fun hk => ?_
  have hs := cellOf_sub hn C W j b k
  rw [hk] at hs
  apply hcl
  cases b
  · exact .inl (hs hr)
  · exact .inr (hs hr)

/-- **Only root-free cells carry loss.** -/
theorem lossAt_root (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin n) → ℝ)
    (root : Fin n) (D : (ofBands d hn).Node) (hr : root ∈ D.val) :
    lossAt hn C L hc hK (T := T) W root D = 0 := by
  refine sum_eq_zero fun j _ => ?_
  by_cases hcl : Cleared C root j
  · exact ite_eq_left hcl
  · rw [ite_eq_right hcl]
    refine sum_eq_zero fun b _ => ?_
    rw [dirLossAt_root hn C L hc hK W root j b D hcl hr,mul_zero]

/-- **The per-cell form of the averaged discarding loss.** -/
theorem discardAverage_eq_cells (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin n) → ℝ)
    (root : Fin n) :
    discardAverage hn C L hc hK (T := T) W root =
      ∑ D : (ofBands d hn).Node, cellWeight hn root D * lossAt hn C L hc hK (T := T) W root D := by
  have hj : ∀ j : Fin (Fintype.card C.Edge),
      (if Cleared C root j then (0:ℝ) else
        ∑ b : Bool, ((C.fullPrescription T).links L hc hK).s (Fin.castAdd _ j) *
          ∑ k ∈ range (sideOf (adjOf C j) b).card,
            stepLoss hn C L hc hK (T := T) W root j b k * min 1 (max 0 (aOf hn C W root j b k))) =
      ∑ D : (ofBands d hn).Node, cellWeight hn root D *
        (if Cleared C root j then 0 else
          ∑ b : Bool, ((C.fullPrescription T).links L hc hK).s (Fin.castAdd _ j) *
            dirLossAt hn C L hc hK (T := T) W root j b D) := by
    intro j
    by_cases hcl : Cleared C root j
    · simp only [hcl,↓reduceIte,mul_zero,sum_const_zero]
    · simp only [hcl,↓reduceIte]
      have hb : ∀ b : Bool, ∑ k ∈ range (sideOf (adjOf C j) b).card,
          stepLoss hn C L hc hK (T := T) W root j b k * min 1 (max 0 (aOf hn C W root j b k)) =
          ∑ D : (ofBands d hn).Node, cellWeight hn root D *
            dirLossAt hn C L hc hK (T := T) W root j b D :=
        fun b => sum_mul_fiber (range (sideOf (adjOf C j) b).card) (cellOf hn C W j b)
          (stepLoss hn C L hc hK (T := T) W root j b) (cellWeight hn root)
      calc ∑ b : Bool, ((C.fullPrescription T).links L hc hK).s (Fin.castAdd _ j) *
            ∑ k ∈ range (sideOf (adjOf C j) b).card,
              stepLoss hn C L hc hK (T := T) W root j b k * min 1 (max 0 (aOf hn C W root j b k))
          = ∑ b : Bool, ∑ D : (ofBands d hn).Node, cellWeight hn root D *
              (((C.fullPrescription T).links L hc hK).s (Fin.castAdd _ j) *
                dirLossAt hn C L hc hK (T := T) W root j b D) := by
            refine sum_congr rfl fun b _ => ?_
            rw [hb b,Finset.mul_sum]
            exact sum_congr rfl fun D _ => by ring
        _ = ∑ D : (ofBands d hn).Node, ∑ b : Bool, cellWeight hn root D *
              (((C.fullPrescription T).links L hc hK).s (Fin.castAdd _ j) *
                dirLossAt hn C L hc hK (T := T) W root j b D) := Finset.sum_comm
        _ = _ := sum_congr rfl fun D _ => by rw [Finset.mul_sum]
  unfold discardAverage lossAt
  rw [sum_congr rfl fun j _ => hj j,Finset.sum_comm]
  refine sum_congr rfl fun D _ => ?_
  rw [Finset.mul_sum]

/-- **`PaperNeedBound` with the discarding loss cell by cell.** -/
theorem paperNeedBound_cells (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (root : Fin n)
    (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin n) → ℝ) :
    PaperNeedBound hn C L hc hK hn2 hT root (clearedTotal C L hc hK (T := T) root +
      ∑ D : (ofBands d hn).Node, cellWeight hn root D * lossAt hn C L hc hK (T := T) W root D +
      ∑ U ∈ univ.image (paperTail C (T := T)),
        sigmaPos C L hc hK root (portionAt (T := T) C L hc hK) U *
          restoreBound (cutSum (splitPoint x root) U - 2)) := by
  rw [← discardAverage_eq_cells]
  exact paperNeedBound_clearDiscard hn C L hc hK hn2 hT root W

/-- The same with the site pools. -/
theorem siteNeedBound_cells (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (root : Fin n)
    (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin n) → ℝ) :
    SiteNeedBound hn C L hc hK hn2 hT root (clearedTotal C L hc hK (T := T) root +
      ∑ D : (ofBands d hn).Node, cellWeight hn root D * lossAt hn C L hc hK (T := T) W root D +
      ∑ U ∈ univ.image (paperTail C (T := T)),
        sigmaPos C L hc hK root (sitePortion (T := T) C) U *
          restoreBound (cutSum (splitPoint x root) U - 2)) := by
  rw [← discardAverage_eq_cells]
  exact siteNeedBound_clearDiscard hn C L hc hK hn2 hT root W

end Cells

end Reservations.Laminar
