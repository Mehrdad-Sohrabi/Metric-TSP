import Reservations.HeadT1Price
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Applying §8's restoration integral to the actual mean
The interval integral and finite sums refer to the original initial
retention, links and schedule. No choice of loss weights is assumed.
-/
noncomputable section
namespace Reservations.Laminar
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open scoped Classical
set_option maxHeartbeats 4000000

theorem needBound_core_tight {n : ℕ} (x : Edge n → ℝ) (r : Fin n) (f ℓ : ℝ → ℝ)
    (hℓ : IntervalIntegrable ℓ MeasureTheory.volume 0 1) (S : Finset (Finset (Cities n)))
    (σ : Finset (Cities n) → ℝ) (hσ : ∀ U, 0 ≤ σ U)
    (hf : ∀ z ∈ Set.Ioo (0:ℝ) 1,
      f z ≤ ℓ z + ∑ U ∈ S, σ U * max 0 (PrimaryFlow.Program.volumeCap x r z U)) :
    ∃ g : ℝ → ℝ, IntervalIntegrable g MeasureTheory.volume 0 1 ∧
      (∀ z ∈ Set.Ioo (0:ℝ) 1, f z ≤ g z) ∧
      (∫ z in (0:ℝ)..1, g z) ≤
        (∫ z in (0:ℝ)..1, ℓ z) + ∑ U ∈ S, σ U * HeadT1.restore (cutSum (splitPoint x r) U - 2) := by
  have hsumint : ∀ U ∈ S, IntervalIntegrable
      (fun z => σ U * max 0 (PrimaryFlow.Program.volumeCap x r z U)) MeasureTheory.volume 0 1 :=
    fun U _ => (capPos_integrable x r U).const_mul _
  have hsum : IntervalIntegrable (fun z => ∑ U ∈ S,
      σ U * max 0 (PrimaryFlow.Program.volumeCap x r z U)) MeasureTheory.volume 0 1 := by
    have := IntervalIntegrable.sum S hsumint
    convert this using 1
    funext z
    simp [Finset.sum_apply]
  refine ⟨fun z => ℓ z + ∑ U ∈ S, σ U * max 0 (PrimaryFlow.Program.volumeCap x r z U),
    hℓ.add hsum,hf,?_⟩
  have e1 : (∫ z in (0:ℝ)..1, ℓ z + ∑ U ∈ S, σ U * max 0 (PrimaryFlow.Program.volumeCap x r z U)) =
      (∫ z in (0:ℝ)..1, ℓ z) + ∫ z in (0:ℝ)..1, ∑ U ∈ S,
        σ U * max 0 (PrimaryFlow.Program.volumeCap x r z U) :=
    intervalIntegral.integral_add hℓ hsum
  have e2 : (∫ z in (0:ℝ)..1, ∑ U ∈ S, σ U * max 0 (PrimaryFlow.Program.volumeCap x r z U)) =
      ∑ U ∈ S, ∫ z in (0:ℝ)..1, σ U * max 0 (PrimaryFlow.Program.volumeCap x r z U) :=
    intervalIntegral.integral_finsetSum hsumint
  have e3 : (∑ U ∈ S, ∫ z in (0:ℝ)..1, σ U * max 0 (PrimaryFlow.Program.volumeCap x r z U)) =
      ∑ U ∈ S, σ U * ∫ z in (0:ℝ)..1, max 0 (PrimaryFlow.Program.volumeCap x r z U) :=
    sum_congr rfl fun U _ => intervalIntegral.integral_const_mul _ _
  rw [e1,e2,e3]
  refine add_le_add le_rfl (sum_le_sum fun U _ => ?_)
  exact mul_le_mul_of_nonneg_left (HeadT1.cap_integral x r U) (hσ U)

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
variable (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)

theorem paperNeedBound_explicit_tight (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (root : Fin n)
    (ℓ : ℝ → ℝ) (hℓ : IntervalIntegrable ℓ MeasureTheory.volume 0 1)
    (hloss : ∀ z ∈ Set.Ioo (0:ℝ) 1,
      (paperPool hn (keep := initKeep x root (Retention.eta z)) (htop := initKeep_top x root _)
        (hsingle := initKeep_single x root _) C L hc hK hT root).loss
        ((C.fullPrescription T).links L hc hK).ledger.m ≤ ℓ z) :
    PaperNeedBound hn C L hc hK hn2 hT root ((∫ z in (0:ℝ)..1, ℓ z) +
      ∑ U ∈ univ.image (paperTail C (T := T)),
        sigmaPos C L hc hK root (portionAt (T := T) C L hc hK) U *
          HeadT1.restore (cutSum (splitPoint x root) U - 2)) :=
  needBound_core_tight x root _ ℓ hℓ _ _ (sigmaPos_nonneg C L hc hK root _)
    fun z hz => (paperNeedOf_le_pos hn C L hc hK hn2 hT root _ _ _ z).trans
      (add_le_add (hloss z hz) le_rfl)

theorem paperNeedBound_average_tight (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (root : Fin n)
    (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin n) → ℝ) :
    PaperNeedBound hn C L hc hK hn2 hT root (avgBound hn C L hc hK (T := T) W root +
      ∑ U ∈ univ.image (paperTail C (T := T)),
        sigmaPos C L hc hK root (portionAt (T := T) C L hc hK) U *
          HeadT1.restore (cutSum (splitPoint x root) U - 2)) := by
  have h := paperNeedBound_explicit_tight hn C L hc hK hn2 hT root (avgMajorant hn C L hc hK (T := T) W root)
    (avgMajorant_integrable hn C L hc hK (T := T) W root)
    fun z _ => (paperPool_loss_le_chainLoss hn C L hc hK hT root W).trans
      (chainLoss_le_avgMajorant hn C L hc hK (T := T) W root z)
  exact paperNeedBound_mono hn C L hc hK h
    (add_le_add (avgMajorant_integral_le hn C L hc hK (T := T) W root) le_rfl)

theorem paperNeedBound_clearDiscard_tight (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (root : Fin n)
    (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin n) → ℝ) :
    PaperNeedBound hn C L hc hK hn2 hT root (clearedTotal C L hc hK (T := T) root +
      discardAverage hn C L hc hK (T := T) W root +
      ∑ U ∈ univ.image (paperTail C (T := T)),
        sigmaPos C L hc hK root (portionAt (T := T) C L hc hK) U *
          HeadT1.restore (cutSum (splitPoint x root) U - 2)) := by
  rw [← avgBound_eq]
  exact paperNeedBound_average_tight hn C L hc hK hn2 hT root W

theorem paperNeedBound_cells_tight (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (root : Fin n)
    (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin n) → ℝ) :
    PaperNeedBound hn C L hc hK hn2 hT root (clearedTotal C L hc hK (T := T) root +
      ∑ D : (ofBands d hn).Node, cellWeight hn root D * lossAt hn C L hc hK (T := T) W root D +
      ∑ U ∈ univ.image (paperTail C (T := T)),
        sigmaPos C L hc hK root (portionAt (T := T) C L hc hK) U *
          HeadT1.restore (cutSum (splitPoint x root) U - 2)) := by
  rw [← discardAverage_eq_cells]
  exact paperNeedBound_clearDiscard_tight hn C L hc hK hn2 hT root W

end Reservations.Laminar

namespace Reservations.Review.Initial
open TSPGap RecursiveTSP Assembly Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed
set_option maxHeartbeats 800000

variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
variable {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
  (C : ChildTrees (ProjectionBound.band c x s hs))
  {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀) (hn2 : 2 ≤ n+1)

local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx
local notation "𝕣" => Fin.last n
local notation "𝕟" => Nat.succ_pos n

/-- A finite explicit upper bound, using any family of chain weights. -/
def sharpCells (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin (n+1)) → ℝ) : ℝ :=
  clearedTotal C 𝕃 hc ht (T := K₀) 𝕣 +
    (∑ U : (ofBands (𝔇) 𝕟).Node, cellWeight 𝕟 𝕣 U * lossAt 𝕟 C 𝕃 hc ht (T := K₀) W 𝕣 U) +
    (∑ U ∈ univ.image (paperTail C (T := K₀)),
      sigmaPos C 𝕃 hc ht 𝕣 (portionAt (T := K₀) C 𝕃 hc ht) U *
        HeadT1.restore (cutSum (splitPoint x 𝕣) U - 2))

theorem mean_le_sharpCells (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin (n+1)) → ℝ) :
    mean hc hx C ht hn2 ≤ sharpCells hc hx C ht W := by
  obtain ⟨g,hg,dom,price⟩ := paperNeedBound_cells_tight 𝕟 C 𝕃 hc ht hn2 ht 𝕣 W
  exact (intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    (integrable hc hx C ht hn2) hg dom).trans price

theorem sharpCells_le (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin (n+1)) → ℝ) :
    sharpCells hc hx C ht W ≤ cellBound hc hx C ht W := by
  refine add_le_add le_rfl (sum_le_sum fun U _ => ?_)
  exact mul_le_mul_of_nonneg_left (HeadT1.restore_le _) (sigmaPos_nonneg C 𝕃 hc ht 𝕣 _ _)

end Reservations.Review.Initial
