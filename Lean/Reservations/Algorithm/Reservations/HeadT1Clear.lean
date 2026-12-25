import Reservations.HeadT1Support
import Reservations.PathChild
import Reservations.TreePrescription
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Combining clearing and restoration at the same remaining child
Root-containing children have the clearing charge 2e. They are
excluded from restoration. The top region is counted separately.
-/
noncomputable section
namespace Reservations.Laminar.HeadT1
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open scoped Classical
set_option maxHeartbeats 3000000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
variable (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)
  (root : Fin n)

def rootCut (x : Vec n) (r : Fin n) (V : Finset (Fin n)) : ℝ :=
  if r ∈ V then 2*Grid.excess x V else 0

def rootOrRestore (x : Vec n) (r : Fin n) (V : Finset (Fin n)) : ℝ :=
  if r ∈ V then 2*Grid.excess x V else restore (Grid.excess x V)

def top (d : Bands c x) : ℝ :=
  ∑ R : d.Region, if R.P = univ then R.price else 0

theorem root_bill :
    2 * (∑ R : d.Region, ∑ U ∈ R.children,
        (if root ∈ U ∧ U ∉ L.removals then R.price * (cutSum x U - 2) else 0)) =
      Grid.bill hc d.u L.removals (rootCut x root) := by
  rw [L.final_bill hc,mul_sum]
  refine sum_congr rfl fun R _ => ?_
  have hfin : (L.localPlan R).final = R.children.filter fun U => U ∉ L.removals := by
    ext U
    rw [mem_filter]
    exact ⟨fun h => ⟨(L.localPlan R).final_sub h,
      (L.final_iff_not_removed ((L.localPlan R).final_sub h)).mp h⟩,
      fun h => (L.final_iff_not_removed h.1).mpr h.2⟩
  rw [hfin,sum_filter,mul_sum,mul_sum]
  refine sum_congr rfl fun U hU => ?_
  unfold rootCut Grid.excess
  rw [ite_eq_right (Grid.member_info (Grid.child_info hc R hU).1).2]
  by_cases hr : root ∈ U <;> by_cases hm : U ∈ L.removals <;> simp [hr,hm] <;> ring

local notation "σ" => sigmaPos C L hc hK root (portionAt (T := T) C L hc hK)

theorem clear_restore :
    clearedTotal C L hc hK (T := T) root +
      (∑ U ∈ univ.image (paperTail C (T := T)),
        σ U * restore (cutSum (splitPoint x root) U - 2)) ≤
      2 * chargeTotal hc d.u (roots c root) + 4 * top d +
      Grid.bill hc d.u L.removals (rootOrRestore x root) := by
  have h := clearedTotal_le_roots C L hc hK (T := T) root
  rw [root_bill L hc root] at h
  refine (add_le_add h (restored_le C L hc hK (T := T) root)).trans_eq ?_
  rw [add_assoc]
  refine congrArg (fun z : ℝ => 2 * chargeTotal hc d.u (roots c root) + 4 * top d + z) ?_
  unfold Grid.bill
  rw [← sum_add_distrib]
  refine sum_congr rfl fun U _ => ?_
  by_cases hu : root ∈ U <;> simp [rootCut,rootOrRestore,refund,hu]

end Reservations.Laminar.HeadT1

namespace Reservations.Review.Initial
open TSPGap RecursiveTSP Assembly Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed
set_option maxHeartbeats 2000000

variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
variable {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
  (C : ChildTrees (ProjectionBound.band c x s hs))
  {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀) (hn2 : 2 ≤ n+1)

local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx
local notation "𝕣" => Fin.last n
local notation "𝕟" => Nat.succ_pos n

def losses (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin (n+1)) → ℝ) : ℝ :=
  ∑ U : (ofBands (𝔇) 𝕟).Node, cellWeight 𝕟 𝕣 U * lossAt 𝕟 C 𝕃 hc ht (T := K₀) W 𝕣 U

theorem mean_le_remaining (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin (n+1)) → ℝ) :
    mean hc hx C ht hn2 ≤ 2 * chargeTotal hc (𝔇).u (roots c 𝕣) + 4 * HeadT1.top (𝔇) +
      losses hc hx C ht W + Grid.bill hc (𝔇).u (𝕃).removals (HeadT1.rootOrRestore x 𝕣) := by
  refine (mean_le_sharpCells hc hx C ht hn2 W).trans ?_
  have h := HeadT1.clear_restore C 𝕃 hc ht (T := K₀) 𝕣
  unfold sharpCells losses
  linarith only [h]

end Reservations.Review.Initial
