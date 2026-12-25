import Reservations.SpecialPoolCover
import Reservations.SiteHeadShadow
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! §8. The advance payment is indexed by both the final retention and
the special walls. Either one can change at a threshold. -/
noncomputable section
namespace Reservations.Laminar.ChainWalls
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open Purchase.Offer.Diagram Hierarchy Multi Wall Matrix
open scoped Classical
set_option maxHeartbeats 850000
set_option maxRecDepth 8800

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T K₀ : Finset (Label n)}
  (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) (ht : IsKruskal (-c) K₀) (hn2 : 2 ≤ n)
  (hT : IsKruskal (-c) T) (root : Fin n) (rule : RetRule n)
  (charge : (Finset (Fin n) → Prop) → Finset (Finset (Fin n)) → ℝ)

/-- The pool uses all directions. Its loss is measured relative to the actual
removal schedule in the ledger, as in the site comparison. -/
def ordinary :=
  headNeedOf hn C L hc ht hn2 hT root
    (fun K a b => chainHeads hn (keep := K) (htop := a) (hsingle := b) C
      (portionAt (T := T) C (HeadSite.everyEdge d hx) hc ht) hT root)
    (fun K a b => chainHeads_spec hn (keep := K) (htop := a) (hsingle := b) C
      (portionAt (T := T) C (HeadSite.everyEdge d hx) hc ht) hT root)
    (fun K a b => chainPoolAt hn (keep := K) (htop := a) (hsingle := b) C (HeadSite.everyEdge d hx) hc ht hT root)
    (fun _ _ _ _ => 0) (fun _ _ _ => 0)

def amount (z : ℝ) :=
  ordinary hn C L hc ht hn2 hT root (procKeep x root rule z)
    (procKeep_top x root rule z) (procKeep_single x root rule z) z +
      charge (procKeep x root rule z) (procWalls x root rule z)

local notation "cost" => amount hn C L hc ht hn2 hT root rule charge

theorem falls : Retention.FallsBetween (keepBreaks x root) (cost) := by
  intro z w hz hzw hw hfree
  have hK := procKeep_const x root rule hzw hfree
  have hW := procWalls_const x root rule hzw hfree
  unfold amount
  refine add_le_add ?_ (le_of_eq (congrArg₂ charge hK.symm hW.symm))
  rw [needOf_congr (ordinary hn C L hc ht hn2 hT root) hK.symm
    (procKeep_top x root rule w) (procKeep_single x root rule w)
    (procKeep_top x root rule z) (procKeep_single x root rule z) w]
  unfold ordinary
  exact headNeed_anti (fun _ _ _ _ => le_rfl) _ _ _ _ hz hzw hw

theorem integrable (pos : ∀ K S, 0 ≤ charge K S) :
    IntervalIntegrable (cost) MeasureTheory.volume 0 1 :=
  (falls hn C L hc ht hn2 hT root rule charge).integrable
    (fun _ hz => le_add_of_le_of_nonneg
      (headNeed_ge (fun _ _ _ _ => le_rfl) (fun _ _ _ => le_rfl) _ _ _ hz.1 hz.2)
      (pos _ _))

theorem fee_table (pos : ∀ K S, 0 ≤ charge K S)
    (g : ℝ → ℝ) (hg : IntervalIntegrable g MeasureTheory.volume 0 1)
    (h : ∀ z ∈ Set.Ioo (0:ℝ) 1, cost z ≤ g z)
    {ε : ℝ} (he : 0 < ε) :
    ∃ tab : Retention.Table,
      (∀ z ∈ Set.Ioc (0:ℝ) 1, cost z ≤ tab.value z) ∧
      tab.average ≤ (∫ z in (0:ℝ)..1, g z) + ε := by
  exact Retention.Table.exists_fit_le (cost) (keepBreaks x root) _
    (fun z hz => le_add_of_le_of_nonneg
      (headNeed_ge (fun _ _ _ _ => le_rfl) (fun _ _ _ => le_rfl) _ _ _ hz.1 hz.2)
      (pos _ _)) (falls hn C L hc ht hn2 hT root rule charge) g hg h he

end Reservations.Laminar.ChainWalls
#print axioms Reservations.Laminar.ChainWalls.fee_table
