import CloudProjectionList
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Computing the descending projection with the required selective counts -/
noncomputable section
namespace Reservations.Paper.Fair.Search
open Finset Selection Selection.System TSPGap Parity DirectedLP SignedJoin
set_option maxHeartbeats 2200000
set_option maxRecDepth 11500
set_option linter.unusedSectionVars false

open scoped Classical
theorem projectRows_correct : ProjectionMaker projectRows := by
  intro I J A V _ _ _ _ _ D l X E _ _ G edge n m k B e p w r row own h hg hh g gen hb
  obtain ⟨d,good,hL⟩ := h.activeRows_words g.complete hb
  have chooseTests (K : Set A) (eq : K = D.ActiveRows d) (j : J) (b : Bool) :
      ∃ R : D.Outward K j b, R.KeepsMarks ∧
        ∀ u, u ∈ testsAt p (own j) b ↔ ∃ a ∈ R.tests, u = queryAt D D.n a := by
    have eq' : K = ↑(D.ActiveRows d).toFinset := by simp [eq]
    rw [eq']
    obtain ⟨P,hP⟩ := D.active_paths hg hh g gen d j b
    have old : ∃ R : D.Outward (↑(D.ActiveRows d).toFinset) j b, R.KeepsMarks := by
      rw [← eq',eq]
      exact ⟨P,hP⟩
    obtain ⟨R,hR⟩ := old
    exact h.choose_path g.complete hb hL j b R hR
  choose paths keep mem using chooseTests _ (D.active_identity d)
  let P : D.Frontier d (D.testRows d (D.ActiveRows d)) := ⟨D.active_identity d,paths,keep⟩
  let Q : D.Projection := ⟨d,D.ActiveRows d,P.paths,P.lone hh g good⟩
  refine ⟨Q,fun j b u => (h.projectRows_iff j b u).trans (mem j b u),?_⟩
  intro Z N raw
  exact P.counts hg hh g (Q.descend.scan hh) (fun _ _ _ => rfl) raw

end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.projectRows_correct
