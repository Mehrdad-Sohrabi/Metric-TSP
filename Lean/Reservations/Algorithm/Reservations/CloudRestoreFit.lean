import Reservations.WallTails
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Retention costs at fixed, certified restoration volumes

A tail with no special allowance uses the usual sweep cap. A fixed
allowance has no effect on the list of breakpoints of the wall process.
-/
noncomputable section
namespace Reservations.Laminar.ChainWalls
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open Purchase.Offer.Diagram Hierarchy Multi Wall Matrix
open scoped Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 8800

variable {n : ℕ}

def allowance (x : Vec n) (root : Fin n) (discount : Finset (Cities n) → Option ℝ)
    (z : ℝ) (U : Finset (Cities n)) :=
  (discount U).getD (PrimaryFlow.Program.volumeCap x root z U)

theorem allowance_anti (x : Vec n) (root : Fin n) (discount : Finset (Cities n) → Option ℝ)
    (U : Finset (Cities n)) {z w : ℝ} (hz : 0 ≤ z) (hzw : z ≤ w) (hw : w ≤ 1) :
    allowance x root discount w U ≤ allowance x root discount z U := by
  unfold allowance
  cases discount U
  · exact volumeCap_anti x root U hz hzw hw
  · exact le_rfl

section
variable {I P C : Type} [PartialOrder P] {V : P → Type}
   {F : Offer n I P C} {H : Hierarchy.Cells (Cities n) V} [Fintype I]
   {x c : Edge n → ℝ} {s : I → ℝ}

private theorem limited_ge (D : Diagram F H) (A : PrimaryFlow F x c s) (spos : ∀ i, 0 ≤ s i)
    {m : I → ℝ} (mnn : ∀ i, 0 ≤ m i) (r : Fin n) (discount : Finset (Cities n) → Option ℝ) {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    (Column.J:ℝ) * (-(∑ d : Dir I, s d.1)) +
      ∑ U : Finset (Cities n), (Column.J:ℝ) * (∑ d : Dir I, s d.1) *
        min (allowance x r discount 1 U) 0 ≤
    (Column.J:ℝ) * A.loss m +
      ∑ U ∈ PrimaryFlow.Program.tails D, tailUnitPos D A U * allowance x r discount z U := by
  have hJ : (0:ℝ) ≤ Column.J := J_nonneg
  have hS : 0 ≤ ∑ d : Dir I, s d.1 := sum_nonneg fun d _ => spos d.1
  refine add_le_add (mul_le_mul_of_nonneg_left (loss_ge A spos mnn) hJ) ?_
  have hneg : ∀ U : Finset (Cities n), (Column.J:ℝ) * (∑ d : Dir I, s d.1) *
      min (allowance x r discount 1 U) 0 ≤ 0 :=
    fun U => mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hJ hS) (min_le_right _ _)
  calc ∑ U : Finset (Cities n), (Column.J:ℝ) * (∑ d : Dir I, s d.1) *
        min (allowance x r discount 1 U) 0
      ≤ ∑ U ∈ PrimaryFlow.Program.tails D, (Column.J:ℝ) * (∑ d : Dir I, s d.1) *
        min (allowance x r discount 1 U) 0 := by
        rw [← sum_compl_add_sum (PrimaryFlow.Program.tails D)]
        have : ∑ U ∈ (PrimaryFlow.Program.tails D)ᶜ, (Column.J:ℝ) * (∑ d : Dir I, s d.1) *
            min (allowance x r discount 1 U) 0 ≤ 0 := sum_nonpos fun U _ => hneg U
        linarith
    _ ≤ ∑ U ∈ PrimaryFlow.Program.tails D, tailUnitPos D A U *
        allowance x r discount z U := by
        refine sum_le_sum fun U _ => ?_
        have ht0 := tailUnitPos_nonneg D A U
        have ht1 := tailUnitPos_le D A spos U
        have hc0 := (min_le_left (allowance x r discount 1 U) 0).trans
          (allowance_anti x r discount U hz hz1 le_rfl)
        have hm : min (allowance x r discount 1 U) 0 ≤ 0 := min_le_right _ _
        exact (mul_le_mul_of_nonpos_right ht1 hm).trans (mul_le_mul_of_nonneg_left hc0 ht0)

end

private theorem limited_need {loss : ℝ} {S : Finset (Finset (Cities n))} {τ σ : Finset (Cities n) → ℝ}
    (allow : Finset (Cities n) → ℝ) (hτ0 : ∀ U, 0 ≤ τ U) (hτ : ∀ U, τ U ≤ (Column.J:ℝ) * σ U) :
    ((Column.J:ℝ) * loss + ∑ U ∈ S, τ U * allow U) / (Column.J:ℝ) ≤
      loss + ∑ U ∈ S, σ U * max 0 (allow U) := by
  have hJ := J_pos'
  rw [div_le_iff₀ hJ,add_mul,mul_comm _ (Column.J:ℝ),Finset.sum_mul]
  refine add_le_add le_rfl (sum_le_sum fun U _ => ?_)
  have hm : allow U ≤
      max 0 (allow U) := le_max_right _ _
  have hm0 : 0 ≤ max 0 (allow U) := le_max_left _ _
  calc τ U * allow U
      ≤ τ U * max 0 (allow U) :=
        mul_le_mul_of_nonneg_left hm (hτ0 U)
    _ ≤ ((Column.J:ℝ) * σ U) * max 0 (allow U) :=
        mul_le_mul_of_nonneg_right (hτ U) hm0
    _ = σ U * max 0 (allow U) * (Column.J:ℝ) := by ring

variable {c x : Vec n} {d : Bands c x} {T K₀ : Finset (Label n)}
  (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) (ht : IsKruskal (-c) K₀) (hn2 : 2 ≤ n)
  (hT : IsKruskal (-c) T) (root : Fin n) (rule : RetRule n)
  (charge : (Finset (Fin n) → Prop) → Finset (Finset (Fin n)) → ℝ)
  (discount : Finset (Cities n) → Option ℝ)

local notation "sched" => HeadSite.everyEdge d hx
local notation "rate" => sigmaPos C (sched) hc ht root (portionAt (T:=T) C (sched) hc ht)

def limitedOrdinary (K : Finset (Fin n) → Prop) (a : K univ) (b : ∀ v, K {v}) (z : ℝ) :=
  let A := chainPoolAt hn (keep := K) (htop := a) (hsingle := b) C (sched) hc ht hT root
  let D := headDiag hn C hc hn2 hT root
    (chainHeads_spec hn (keep := K) (htop := a) (hsingle := b) C
      (portionAt (T := T) C (sched) hc ht) hT root)
  ((Column.J:ℝ) * A.loss ((C.fullPrescription T).links L hc ht).ledger.m +
    ∑ U ∈ PrimaryFlow.Program.tails D,
      tailUnitPos D A U * allowance x root discount z U) / (Column.J:ℝ)

def limitedAmount (z : ℝ) :=
  limitedOrdinary hn C L hc ht hn2 hT root discount (procKeep x root rule z)
    (procKeep_top x root rule z) (procKeep_single x root rule z) z +
      charge (procKeep x root rule z) (procWalls x root rule z)

local notation "cost" => limitedAmount hn C L hc ht hn2 hT root rule charge discount

theorem limited_falls : Retention.FallsBetween (keepBreaks x root) (cost) := by
  intro z w hz hzw hw hfree
  have hK := procKeep_const x root rule hzw hfree
  have hW := procWalls_const x root rule hzw hfree
  unfold limitedAmount
  refine add_le_add ?_ (le_of_eq (congrArg₂ charge hK.symm hW.symm))
  rw [needOf_congr (limitedOrdinary hn C L hc ht hn2 hT root discount) hK.symm
    (procKeep_top x root rule w) (procKeep_single x root rule w)
    (procKeep_top x root rule z) (procKeep_single x root rule z) w]
  unfold limitedOrdinary
  refine div_le_div_of_nonneg_right (add_le_add le_rfl (sum_le_sum fun U _ => ?_)) J_pos'.le
  exact mul_le_mul_of_nonneg_left (allowance_anti x root discount U hz hzw hw)
    (tailUnitPos_nonneg _ _ U)

theorem limited_lower (pos : ∀ K S, 0 ≤ charge K S) :
    ∃ b, ∀ z ∈ Set.Icc (0:ℝ) 1, b ≤ cost z := by
  let S := ∑ dd : Dir (Fin ((C.fullPrescription T).links L hc ht).count), ((C.fullPrescription T).links L hc ht).s dd.1
  refine ⟨((Column.J:ℝ) * (-S) + ∑ U : Finset (Cities n), (Column.J:ℝ) * S *
    min (allowance x root discount 1 U) 0) / (Column.J:ℝ),?_⟩
  intro z hz
  unfold limitedAmount limitedOrdinary
  exact le_add_of_le_of_nonneg (div_le_div_of_nonneg_right
    (limited_ge _ _ (fun i => ((C.fullPrescription T).links L hc ht).pos i) (ledger_m_nonneg C L hc ht)
      root discount hz.1 hz.2) J_pos'.le) (pos _ _)

theorem limited_integrable (pos : ∀ K S, 0 ≤ charge K S) :
    IntervalIntegrable (cost) MeasureTheory.volume 0 1 := by
  obtain ⟨_,lb⟩ := limited_lower hn C L hc ht hn2 hT root rule charge discount pos
  exact (limited_falls hn C L hc ht hn2 hT root rule charge discount).integrable lb

theorem limited_tail_bound (z : ℝ) :
    cost z ≤ running hn C L hc ht hT root rule charge z +
      ∑ U ∈ univ.image (paperTail C (T:=T)), rate U *
        max 0 (allowance x root discount z U) := by
  unfold limitedAmount limitedOrdinary running
  dsimp only
  rw [add_right_comm _ (charge _ _)]
  refine add_le_add ?_ le_rfl
  unfold headDiag
  rw [tail_set hn C hc (portionAt (T:=T) C (sched) hc ht) hn2 hT root]
  exact limited_need (allowance x root discount z) (fun U => tailUnitPos_nonneg _ _ U)
    (fun U => tail_price hn C (sched) hc ht hn2 hT root U)

end Reservations.Laminar.ChainWalls
#print axioms Reservations.Laminar.ChainWalls.limited_integrable
#print axioms Reservations.Laminar.ChainWalls.limited_tail_bound

