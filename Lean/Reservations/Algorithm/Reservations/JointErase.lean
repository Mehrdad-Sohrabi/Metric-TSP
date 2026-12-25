import Reservations.SiteHeadTable
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! # Deleting unused directions of a primary flow
An erased direction carries zero flow. Its reserved endpoint
and all admissibility choices are unchanged. -/
noncomputable section
namespace Reservations.Purchase.Offer.PrimaryFlow
open Finset TSPGap Cover Hierarchy Multi Wall Matrix Twins
open scoped Classical
variable {n : ℕ} {I P C : Type} [Fintype I] {F : Offer n I P C}
  {x c : Edge n → ℝ} {s : I → ℝ} (A : PrimaryFlow F x c s)

def erase (skip : Dir I → Prop) : PrimaryFlow F x c s where
  a d := if skip d then 0 else A.a d
  u := A.u
  v := A.v
  nn := by
    intro d h t
    split
    · exact le_rfl
    exact A.nn d h t
  vol := by
    intro d
    split
    · simp [volume]
    exact A.vol d
  split := by
    intro h t
    apply le_trans _ (A.split h t)
    apply sum_le_sum
    intro d _
    split
    · exact A.nn d h t
    exact le_rfl
  prim := by
    intro d
    split
    · intro h t hne
      exact (hne rfl).elim
    exact A.prim d
  pick := A.pick
  price := A.price
  extras := A.extras

end Reservations.Purchase.Offer.PrimaryFlow

namespace Reservations.Laminar
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open scoped Classical
set_option maxHeartbeats 3600000
set_option maxRecDepth 9400
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
variable (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)

def smallerNeedOf (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (root : Fin n)
    (K : Finset (Fin n) → Prop) (htop : K univ) (hsingle : ∀ v, K {v}) (z : ℝ)
    (erase : Dir (Fin (Fintype.card C.Edge + (zeroEdges c T).card)) → Prop) : ℝ :=
  ((Column.J:ℝ) * ((sitePool hn (keep := K) (htop := htop) (hsingle := hsingle) C L hc hK hT
      root).erase erase).loss ((C.fullPrescription T).links L hc hK).ledger.m +
    ∑ U ∈ PrimaryFlow.Program.tails (diagramWith hn root (fullLabels d C (T := T))
        (paperHeadsWith_spec hn (keep := K) (htop := htop) (hsingle := hsingle) C
          (sitePortion (T := T) C) hT root) hn2 hT hc),
      tailUnitPos (diagramWith hn root (fullLabels d C (T := T))
        (paperHeadsWith_spec hn (keep := K) (htop := htop) (hsingle := hsingle) C
          (sitePortion (T := T) C) hT root) hn2 hT hc)
        ((sitePool hn (keep := K) (htop := htop) (hsingle := hsingle) C L hc hK hT root).erase erase) U *
        PrimaryFlow.Program.volumeCap x root z U) / (Column.J:ℝ)

def SmallerBound (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (root : Fin n) 
    (erase : Dir (Fin (Fintype.card C.Edge + (zeroEdges c T).card)) → Prop) (X : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, IntervalIntegrable g MeasureTheory.volume 0 1 ∧
    (∀ z ∈ Set.Ioo (0:ℝ) 1, smallerNeedOf hn C L hc hK hn2 hT root
      (initKeep x root (Retention.eta z)) (initKeep_top x root _) (initKeep_single x root _) z erase ≤ g z) ∧
    (∫ z in (0:ℝ)..1, g z) ≤ X
end Reservations.Laminar
