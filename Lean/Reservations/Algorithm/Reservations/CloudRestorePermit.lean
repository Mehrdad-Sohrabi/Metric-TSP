import Reservations.CloudRestorePrincipal
import Reservations.CloudRestoreDiscount
import Reservations.CloudCycleStock
import Reservations.CloudRestoreFit
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


noncomputable section
namespace Reservations.Laminar.ChainWalls
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open scoped Classical
set_option maxHeartbeats 3200000
set_option maxRecDepth 9400
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T K₀ : Finset (Label n)}
  (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n}
  (hc : IsMetric c) (hK : IsKruskal (-c) K₀) (hn2 : 2 ≤ n)
  (hT : IsKruskal (-c) T) (root : Fin n)
local notation "sched" => HeadSite.everyEdge d hx
local notation "por" => portionAt (T := T) C (sched) hc hK

open HeadSite HeadSite.Access Assembly
theorem discounts_valid (L : d.Schedules hx) (rev : ReverseCover L C) (rule : RetRule n)
    (z : ℝ) (S : Finset (Cities n)) :
    PrimaryFlow.Permitted (headDiag hn C hc hn2 hT root
      (procChainSpec hn C (sched) hc hK hT root rule z))
      (procChainPool hn C (sched) hc hK hT root rule z)
      z S (allowance x root (discounts C L root) z S) := by
  by_cases lifted : ∃ U : Piece n, Family.lift U = S
  · obtain ⟨U,rfl⟩ := lifted
    rw [allowance,discounts_lift,capFor]
    split
    · rename_i hu
      split
      · rename_i ok
        simp only [Option.getD_some,capAtSite]
        rcases le_total (principalExcess L hu.choose U) (inbound C U) with a|a
        · rw [min_eq_left a]
          exact .inr (.inl (principal_limit hn C hc hK hn2 hT root L rev hu.choose
            hu.choose_spec ok.1))
        rw [min_eq_right a]
        exact .inr (.inr (proc_stock hn C hc hK hn2 hT root rule z U))
      exact .inl le_rfl
    exact .inl le_rfl
  rw [allowance,discounts,dite_eq_right lifted]
  exact .inl le_rfl

end Reservations.Laminar.ChainWalls
#print axioms Reservations.Laminar.ChainWalls.discounts_valid
