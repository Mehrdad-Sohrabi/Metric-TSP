import Reservations.StopNeed
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Threshold table with zero restoration prices on certified stopped tails -/
noncomputable section
namespace Reservations.Laminar
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open scoped Classical
set_option maxHeartbeats 4100000
set_option maxRecDepth 11000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
variable (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)


variable (stop : Finset (Cities n) → Prop)
open Purchase.Offer.Diagram Hierarchy Multi Wall Matrix

def Stops (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (root : Fin n)
    (erase : Purchase.Dir (Fin (Fintype.card C.Edge + (zeroEdges c T).card)) → Prop) (z : ℝ) : Prop :=
  let D := diagramWith hn root (fullLabels d C (T := T))
      (paperHeadsWith_spec hn (keep := initKeep x root (Retention.eta z))
        (htop := initKeep_top x root _) (hsingle := initKeep_single x root _) C
        (sitePortion (T := T) C) hT root) hn2 hT hc
  let A := (sitePool hn (keep := initKeep x root (Retention.eta z))
        (htop := initKeep_top x root _) (hsingle := initKeep_single x root _) C L hc hK hT root).erase erase
  ∀ l, A.Payable D l → ¬stop (D.tail l.1)

theorem stoppedFlowsAt {tab : Retention.Table} {z : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1)
    (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (root : Fin n)
    (est : (diagramWith hn root (fullLabels d C (T := T))
      (paperHeadsWith_spec hn (keep := initKeep x root (Retention.eta z))
        (htop := initKeep_top x root _) (hsingle := initKeep_single x root _) C
        (sitePortion (T := T) C) hT root)
      hn2 hT hc).ProjAt c)
    (erase : Purchase.Dir (Fin (Fintype.card C.Edge + (zeroEdges c T).card)) → Prop)
    (safe : Stops hn C L hc hK stop hn2 hT root erase z)
    (final : stoppedNeedOf hn C L hc hK stop hn2 hT root
      (initKeep x root (Retention.eta z)) (initKeep_top x root _) (initKeep_single x root _) z
      erase ≤ tab.value z) :
    OnFlows ((C.fullPrescription T).links L hc hK) tab z := by
  let D := diagramWith hn root (fullLabels d C (T := T))
      (paperHeadsWith_spec hn (keep := initKeep x root (Retention.eta z))
        (htop := initKeep_top x root _) (hsingle := initKeep_single x root _) C
        (sitePortion (T := T) C) hT root) hn2 hT hc
  let A := (sitePool hn (keep := initKeep x root (Retention.eta z))
        (htop := initKeep_top x root _) (hsingle := initKeep_single x root _) C L hc hK hT root).erase erase
  refine OnFlows.of_payable hz (diagramWith hn root (fullLabels d C (T := T))
      (paperHeadsWith_spec hn C (sitePortion (T := T) C) hT root) hn2 hT hc)
    (diagramWith_admissible hn root _ _ hn2 hT hc) (diagramWith_nested hn root _ _ hn2 hT hc)
    (C.full_count hn hc hT) (all_with hn root _ _ hn2 hT hc) (good_gen hn root L hc hK hT)
    (C.full_off L hc hT hK)
    (spanning_gen hn root _ L hc hK (paperHeadsWith_spec hn C (sitePortion (T := T) C) hT root) hT)
    ((sitePool hn C L hc hK hT root).erase erase) est (diagramWith_virtual hn root _ _ hn2 hT hc)
    (stoppedUnit stop D A) (stoppedUnit_nonneg stop D A) ?_
    (fun _ => 0) (fun _ => le_rfl) ?_ ?_
  · intro l hl
    change _ ≤ if stop (D.tail l.1) then 0 else tailUnitPos D A (D.tail l.1)
    have none : ¬stop (D.tail l.1) := safe l hl
    rw [ite_eq_right none]
    exact tailUnitPos_price D A (fun k hk => sitePool_cheap hn C L hc hK hT root k
      (PrimaryFlow.erased_positive _ erase k hk)) l hl.positive
  · intro r one large
    exact absurd large (not_lt.mpr (initial_supply_with hn C hc hx hz root _ _ hn2 hT r one))
  · simp only [zero_mul,sum_const_zero,add_zero]
    unfold stoppedNeedOf at final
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


open Purchase.Offer.Diagram Purchase

def StoppedOpen (tab : Retention.Table) : Prop :=
  ∃ (stop : Finset (Cities (n+1)) → Prop)
    (erase : Purchase.Dir (Fin (Fintype.card C.Edge + (zeroEdges c K₀).card)) → Prop),
    ∀ z : ℚ, (z:ℝ) ∈ Set.Ioo (0:ℝ) 1 → (z:ℝ) ∉ tab.cuts →
      Stops 𝕟 C 𝕃 hc ht stop hn2 ht 𝕣 erase z ∧
      stoppedNeedOf 𝕟 C 𝕃 hc ht stop hn2 ht 𝕣 (initKeep x 𝕣 (Retention.eta z))
        (initKeep_top x 𝕣 _) (initKeep_single x 𝕣 _) z erase ≤ tab.value z

theorem stopped_rows {X : ℝ} {stop : Finset (Cities (n+1)) → Prop}
    {erase : Purchase.Dir (Fin (Fintype.card C.Edge + (zeroEdges c K₀).card)) → Prop}
    (bound : StoppedBound 𝕟 C 𝕃 hc ht stop hn2 ht 𝕣 erase X)
    (safe : ∀ z : ℚ, (z:ℝ) ∈ Set.Ioo (0:ℝ) 1 → Stops 𝕟 C 𝕃 hc ht stop hn2 ht 𝕣 erase z)
    {ε : ℝ} (he : 0 < ε) :
    ∃ tab, StoppedOpen hc hx C ht hn2 tab ∧ ∀ q β,
      headAt hc 𝕃 tab q β ≤ siteHeadCharge (s := s) (hs := hs) hc hx q X β + (gamma:ℝ)*ε := by
  obtain ⟨tab,dom,havg⟩ := stopped_table 𝕟 C 𝕃 hc ht stop hn2 ht 𝕣 erase bound he
  refine ⟨tab,⟨stop,erase,fun z hz _ => ⟨safe z hz,dom z ⟨hz.1,hz.2.le⟩⟩⟩,?_⟩
  intro q β
  unfold headAt siteHeadCharge
  linarith only [mul_le_mul_of_nonneg_left havg HeadPole.gamma_nn]

theorem stoppedFlows {tab : Retention.Table} {z : ℚ}
    (ho : StoppedOpen hc hx C ht hn2 tab)
    (hz : (z:ℝ) ∈ Set.Ioo (0:ℝ) 1) (hcuts : (z:ℝ) ∉ tab.cuts)
    (est : (diagramWith 𝕟 𝕣 (fullLabels 𝔇 C (T := K₀))
      (paperHeadsWith_spec 𝕟 (keep := initKeep x 𝕣 (Retention.eta z))
        (htop := initKeep_top x 𝕣 _) (hsingle := initKeep_single x 𝕣 _) C
        (sitePortion (T := K₀) C) ht 𝕣)
      hn2 ht hc).ProjAt c) : OnFlows ((C.fullPrescription K₀).links 𝕃 hc ht) tab z := by
  obtain ⟨stop,erase,h⟩ := ho
  obtain ⟨safe,final⟩ := h z hz hcuts
  exact stoppedFlowsAt 𝕟 C 𝕃 hc ht stop hz hn2 ht 𝕣 est erase safe final

#print axioms stopped_rows
#print axioms stoppedFlows
end Reservations.Assembly
