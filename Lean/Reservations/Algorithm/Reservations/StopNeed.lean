import Reservations.StopCost
import Reservations.JointSmaller
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Sweep prices with geometric stops
No call to the strict stopping test modifies a pool or its direction.
Only the restoration price is zeroed out.
-/
noncomputable section
namespace Reservations.Laminar
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open scoped Classical
set_option maxHeartbeats 3700000
set_option maxRecDepth 9400

section Bounds
variable {n : ℕ} {I P C : Type} [PartialOrder P] {V : P → Type}
   {F : Offer n I P C} {H : Hierarchy.Cells (Cities n) V} [Fintype I]
   {x c : Edge n → ℝ} {s : I → ℝ}


variable (stop : Finset (Cities n) → Prop)
def stoppedUnit (D : Diagram F H) (A : PrimaryFlow F x c s) (U : Finset (Cities n)) :=
  if stop U then 0 else tailUnitPos D A U

theorem stoppedUnit_nonneg (D : Diagram F H) (A : PrimaryFlow F x c s) (U : Finset (Cities n)) :
    0 ≤ stoppedUnit stop D A U := by
  unfold stoppedUnit
  split
  · exact le_rfl
  exact tailUnitPos_nonneg D A U

theorem stopped_ge (D : Diagram F H) (A : PrimaryFlow F x c s) (spos : ∀ i, 0 ≤ s i)
    {m : I → ℝ} (mnn : ∀ i, 0 ≤ m i) (r : Fin n) {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    (Column.J:ℝ) * (-(∑ d : Dir I, s d.1)) +
      ∑ U : Finset (Cities n), (Column.J:ℝ) * (∑ d : Dir I, s d.1) *
        min ((cutSum (splitPoint x r) U - 2) / 2) 0 ≤
    (Column.J:ℝ) * A.loss m +
      ∑ U ∈ PrimaryFlow.Program.tails D, stoppedUnit stop D A U * PrimaryFlow.Program.volumeCap x r z U := by
  have hJ : (0:ℝ) ≤ Column.J := J_nonneg
  have hS : 0 ≤ ∑ d : Dir I, s d.1 := sum_nonneg fun d _ => spos d.1
  refine add_le_add (mul_le_mul_of_nonneg_left (loss_ge A spos mnn) hJ) ?_
  have hneg : ∀ U : Finset (Cities n), (Column.J:ℝ) * (∑ d : Dir I, s d.1) *
      min ((cutSum (splitPoint x r) U - 2) / 2) 0 ≤ 0 :=
    fun U => mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hJ hS) (min_le_right _ _)
  calc ∑ U : Finset (Cities n), (Column.J:ℝ) * (∑ d : Dir I, s d.1) *
        min ((cutSum (splitPoint x r) U - 2) / 2) 0
      ≤ ∑ U ∈ PrimaryFlow.Program.tails D, (Column.J:ℝ) * (∑ d : Dir I, s d.1) *
        min ((cutSum (splitPoint x r) U - 2) / 2) 0 := by
        rw [← sum_compl_add_sum (PrimaryFlow.Program.tails D)]
        have : ∑ U ∈ (PrimaryFlow.Program.tails D)ᶜ, (Column.J:ℝ) * (∑ d : Dir I, s d.1) *
            min ((cutSum (splitPoint x r) U - 2) / 2) 0 ≤ 0 := sum_nonpos fun U _ => hneg U
        linarith
    _ ≤ ∑ U ∈ PrimaryFlow.Program.tails D, stoppedUnit stop D A U *
        PrimaryFlow.Program.volumeCap x r z U := by
        refine sum_le_sum fun U _ => ?_
        have ht0 := tailUnitPos_nonneg D A U
        have ht1 := tailUnitPos_le D A spos U
        have hc0 := volumeCap_ge x r U hz hz1
        have hm : min ((cutSum (splitPoint x r) U - 2) / 2) 0 ≤ 0 := min_le_right _ _
        unfold stoppedUnit
        split
        · rw [zero_mul]; exact hneg U
        exact (mul_le_mul_of_nonpos_right ht1 hm).trans (mul_le_mul_of_nonneg_left hc0 ht0)

end Bounds

section Instances
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
variable (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)

variable (stop : Finset (Cities n) → Prop)

def stoppedNeedOf (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (root : Fin n)
    (K : Finset (Fin n) → Prop) (htop : K univ) (hsingle : ∀ v, K {v}) (z : ℝ)
    (erase : Dir (Fin (Fintype.card C.Edge + (zeroEdges c T).card)) → Prop) : ℝ :=
  ((Column.J:ℝ) * ((sitePool hn (keep := K) (htop := htop) (hsingle := hsingle) C L hc hK hT
      root).erase erase).loss ((C.fullPrescription T).links L hc hK).ledger.m +
    ∑ U ∈ PrimaryFlow.Program.tails (diagramWith hn root (fullLabels d C (T := T))
        (paperHeadsWith_spec hn (keep := K) (htop := htop) (hsingle := hsingle) C
          (sitePortion (T := T) C) hT root) hn2 hT hc),
      stoppedUnit stop (diagramWith hn root (fullLabels d C (T := T))
        (paperHeadsWith_spec hn (keep := K) (htop := htop) (hsingle := hsingle) C
          (sitePortion (T := T) C) hT root) hn2 hT hc)
        ((sitePool hn (keep := K) (htop := htop) (hsingle := hsingle) C L hc hK hT root).erase erase) U *
        PrimaryFlow.Program.volumeCap x root z U) / (Column.J:ℝ)

def StoppedBound (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (root : Fin n) 
    (erase : Dir (Fin (Fintype.card C.Edge + (zeroEdges c T).card)) → Prop) (X : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, IntervalIntegrable g MeasureTheory.volume 0 1 ∧
    (∀ z ∈ Set.Ioo (0:ℝ) 1, stoppedNeedOf hn C L hc hK stop hn2 hT root
      (initKeep x root (Retention.eta z)) (initKeep_top x root _) (initKeep_single x root _) z erase ≤ g z) ∧
    (∫ z in (0:ℝ)..1, g z) ≤ X

theorem stopped_table (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (root : Fin n)
    (erase : Dir (Fin (Fintype.card C.Edge + (zeroEdges c T).card)) → Prop) {X : ℝ} (bound : StoppedBound hn C L hc hK stop hn2 hT root erase X)
    {ε : ℝ} (he : 0 < ε) :
    ∃ tab : Retention.Table, (∀ z ∈ Set.Ioc (0:ℝ) 1,
      stoppedNeedOf hn C L hc hK stop hn2 hT root (initKeep x root (Retention.eta z))
        (initKeep_top x root _) (initKeep_single x root _) z erase ≤ tab.value z) ∧
      tab.average ≤ X + ε := by
  obtain ⟨g,hg,hfg,hint⟩ := bound
  have hJ := J_pos'
  have spos := fun i => ((C.fullPrescription T).links L hc hK).pos i
  set S := ∑ dd : Dir (Fin ((C.fullPrescription T).links L hc hK).count),
    ((C.fullPrescription T).links L hc hK).s dd.1 with hS
  have hanti : ∀ (K : Finset (Fin n) → Prop) (a : K univ) (b : ∀ v, K {v}) (z w : ℝ), 0 ≤ z →
      z ≤ w → w ≤ 1 → stoppedNeedOf hn C L hc hK stop hn2 hT root K a b w erase ≤
        stoppedNeedOf hn C L hc hK stop hn2 hT root K a b z erase := by
    intro K a b z w hz hzw hw
    unfold stoppedNeedOf
    refine div_le_div_of_nonneg_right (add_le_add le_rfl (sum_le_sum fun U _ => ?_)) hJ.le
    exact mul_le_mul_of_nonneg_left (volumeCap_anti x root U hz hzw hw)
      (stoppedUnit_nonneg stop _ _ U)
  have hlo : ∀ z ∈ Set.Icc (0:ℝ) 1,
      (Column.J * (-S) + ∑ U : Finset (Cities n), Column.J * S *
        min ((cutSum (splitPoint x root) U - 2) / 2) 0) / Column.J ≤
      stoppedNeedOf hn C L hc hK stop hn2 hT root (initKeep x root (Retention.eta z))
        (initKeep_top x root _) (initKeep_single x root _) z erase := by
    intro z hz
    unfold stoppedNeedOf
    exact div_le_div_of_nonneg_right
      (stopped_ge stop _ _ spos (ledger_m_nonneg C L hc hK) root hz.1 hz.2) hJ.le
  obtain ⟨tab,hdom,havg⟩ := keep_table x root
    (fun K a b z => stoppedNeedOf hn C L hc hK stop hn2 hT root K a b z erase)
    hanti _ hlo g hg hfg he
  exact ⟨tab,hdom,havg.trans (add_le_add_left hint _)⟩

end Instances
end Reservations.Laminar
#print axioms Reservations.Laminar.stopped_table
