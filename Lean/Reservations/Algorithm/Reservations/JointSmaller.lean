import Reservations.JointErase
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! # Charging an arbitrary fixed omission of directions -/
noncomputable section
namespace Reservations.Purchase.Offer.PrimaryFlow
open Finset TSPGap Cover Hierarchy Multi Wall Matrix Twins
open scoped Classical
variable {n : ℕ} {I P C : Type} [Fintype I] {F : Offer n I P C}
  {x c : Edge n → ℝ} {s : I → ℝ} (A : PrimaryFlow F x c s)

theorem erased_positive (skip : Dir I → Prop) (l : LabelPart n I)
    (h : 0 < (A.erase skip).weight l) : 0 < A.weight l := by
  by_cases e : skip l.1
  · simp [weight,erase,e] at h
  simpa [weight,erase,e] using h
end Reservations.Purchase.Offer.PrimaryFlow

namespace Reservations.Laminar
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open scoped Classical
set_option maxHeartbeats 4100000
set_option maxRecDepth 11000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
variable (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)

theorem smaller_table (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (root : Fin n)
    (erase : Dir (Fin (Fintype.card C.Edge + (zeroEdges c T).card)) → Prop) {X : ℝ} (bound : SmallerBound hn C L hc hK hn2 hT root erase X)
    {ε : ℝ} (he : 0 < ε) :
    ∃ tab : Retention.Table, (∀ z ∈ Set.Ioc (0:ℝ) 1,
      smallerNeedOf hn C L hc hK hn2 hT root (initKeep x root (Retention.eta z))
        (initKeep_top x root _) (initKeep_single x root _) z erase ≤ tab.value z) ∧
      tab.average ≤ X + ε := by
  obtain ⟨g,hg,hfg,hint⟩ := bound
  have hJ := J_pos'
  have spos := fun i => ((C.fullPrescription T).links L hc hK).pos i
  set S := ∑ dd : Dir (Fin ((C.fullPrescription T).links L hc hK).count),
    ((C.fullPrescription T).links L hc hK).s dd.1 with hS
  have hanti : ∀ (K : Finset (Fin n) → Prop) (a : K univ) (b : ∀ v, K {v}) (z w : ℝ), 0 ≤ z →
      z ≤ w → w ≤ 1 → smallerNeedOf hn C L hc hK hn2 hT root K a b w erase ≤
        smallerNeedOf hn C L hc hK hn2 hT root K a b z erase := by
    intro K a b z w hz hzw hw
    unfold smallerNeedOf
    refine div_le_div_of_nonneg_right (add_le_add le_rfl (sum_le_sum fun U _ => ?_)) hJ.le
    exact mul_le_mul_of_nonneg_left (volumeCap_anti x root U hz hzw hw)
      (tailUnitPos_nonneg _ _ U)
  have hlo : ∀ z ∈ Set.Icc (0:ℝ) 1,
      (Column.J * (-S) + ∑ U : Finset (Cities n), Column.J * S *
        min ((cutSum (splitPoint x root) U - 2) / 2) 0) / Column.J ≤
      smallerNeedOf hn C L hc hK hn2 hT root (initKeep x root (Retention.eta z))
        (initKeep_top x root _) (initKeep_single x root _) z erase := by
    intro z hz
    unfold smallerNeedOf
    exact div_le_div_of_nonneg_right
      (need_ge _ _ spos (ledger_m_nonneg C L hc hK) root hz.1 hz.2) hJ.le
  obtain ⟨tab,hdom,havg⟩ := keep_table x root
    (fun K a b z => smallerNeedOf hn C L hc hK hn2 hT root K a b z erase)
    hanti _ hlo g hg hfg he
  exact ⟨tab,hdom,havg.trans (add_le_add_left hint _)⟩

open Purchase.Offer.Diagram Hierarchy Multi Wall Matrix
theorem smallerFlows {tab : Retention.Table} {z : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1)
    (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (root : Fin n)
    (est : (diagramWith hn root (fullLabels d C (T := T))
      (paperHeadsWith_spec hn (keep := initKeep x root (Retention.eta z))
        (htop := initKeep_top x root _) (hsingle := initKeep_single x root _) C
        (sitePortion (T := T) C) hT root)
      hn2 hT hc).ProjAt c)
    (erase : Dir (Fin (Fintype.card C.Edge + (zeroEdges c T).card)) → Prop)
    (final : smallerNeedOf hn C L hc hK hn2 hT root
      (initKeep x root (Retention.eta z)) (initKeep_top x root _) (initKeep_single x root _) z
      erase ≤ tab.value z) :
    OnFlows ((C.fullPrescription T).links L hc hK) tab z := by
  refine OnFlows.of_prices hz (diagramWith hn root (fullLabels d C (T := T))
      (paperHeadsWith_spec hn C (sitePortion (T := T) C) hT root) hn2 hT hc)
    (diagramWith_admissible hn root _ _ hn2 hT hc) (diagramWith_nested hn root _ _ hn2 hT hc)
    (C.full_count hn hc hT) (all_with hn root _ _ hn2 hT hc) (good_gen hn root L hc hK hT)
    (C.full_off L hc hT hK)
    (spanning_gen hn root _ L hc hK (paperHeadsWith_spec hn C (sitePortion (T := T) C) hT root) hT)
    ((sitePool hn C L hc hK hT root).erase erase) est (diagramWith_virtual hn root _ _ hn2 hT hc)
    (tailUnitPos _ _) (tailUnitPos_nonneg _ _)
    (tailUnitPos_price _ _ (fun l hl => sitePool_cheap hn C L hc hK hT root l
      (PrimaryFlow.erased_positive _ erase l hl)))
    (fun _ => 0) (fun _ => le_rfl) ?_ ?_
  · intro r one large
    exact absurd large (not_lt.mpr (initial_supply_with hn C hc hx hz root _ _ hn2 hT r one))
  · simp only [zero_mul,sum_const_zero,add_zero]
    unfold smallerNeedOf at final
    rw [div_le_iff₀ J_pos',mul_comm (tab.value _)] at final
    exact final

end Reservations.Laminar

namespace Reservations.Assembly
open TSPGap RecursiveTSP Finset Classical Column Grid Bands.Schedules Laminar
  Reservations.Directed Review
set_option maxHeartbeats 4600000
variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
variable {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
  (C : ChildTrees (ProjectionBound.band c x s hs))
  {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀) (hn2 : 2 ≤ n+1)
local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx
local notation "𝕣" => Fin.last n
local notation "𝕟" => Nat.succ_pos n

def SmallerOpen (tab : Retention.Table) : Prop :=
  ∃ erase : Purchase.Dir (Fin (Fintype.card C.Edge + (zeroEdges c K₀).card)) → Prop,
    ∀ z : ℚ, (z:ℝ) ∈ Set.Ioo (0:ℝ) 1 → (z:ℝ) ∉ tab.cuts →
      smallerNeedOf 𝕟 C 𝕃 hc ht hn2 ht 𝕣 (initKeep x 𝕣 (Retention.eta z))
        (initKeep_top x 𝕣 _) (initKeep_single x 𝕣 _) z erase ≤ tab.value z

theorem smaller_rows {X : ℝ}
    {erase : Purchase.Dir (Fin (Fintype.card C.Edge + (zeroEdges c K₀).card)) → Prop}
    (bound : SmallerBound 𝕟 C 𝕃 hc ht hn2 ht 𝕣 erase X) {ε : ℝ} (he : 0 < ε) :
    ∃ tab, SmallerOpen hc hx C ht hn2 tab ∧ ∀ q β,
      headAt hc 𝕃 tab q β ≤ siteHeadCharge (s := s) (hs := hs) hc hx q X β + (gamma:ℝ)*ε := by
  obtain ⟨tab,dom,havg⟩ := smaller_table 𝕟 C 𝕃 hc ht hn2 ht 𝕣 erase bound he
  refine ⟨tab,⟨erase, fun z hz _ => dom z ⟨hz.1,hz.2.le⟩⟩,?_⟩
  intro q β
  unfold headAt siteHeadCharge
  linarith only [mul_le_mul_of_nonneg_left havg HeadPole.gamma_nn]

#print axioms smaller_rows
#print axioms Laminar.smallerFlows
end Reservations.Assembly
