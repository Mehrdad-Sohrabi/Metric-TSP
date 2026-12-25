import Reservations.PaperFrontier

/-!
# The descending projection and selective test counts on physical rows

The only table input is the list of representation types, integer
bounds and P incidences. The graph construction chooses the deletions
and both outward tests for every designation. The upper and lower
test-list conditions are proved for these same choices.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity
open Cover.CycleTree (Represents)
open scoped Classical
set_option maxHeartbeats 300000
variable {I J A V : Type} [AddCommGroup A] [Module F A] (D : System I J A)

theorem active_identity (d : J → Bool) :
    D.testRows d (D.ActiveRows d) = D.ActiveRows d := by
  ext a
  constructor
  · rintro (h|⟨rep,j,m,_,top,rfl⟩|h)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (D.empty_present d top rep)
    exact h
  exact fun h => Or.inr (Or.inr h)

theorem projection_of_graph [Fintype I] [Fintype A] [Fintype J] {l : I → V × V}
    (hg : Represents l D.raw univ) (hh : D.Distinct) (g : D.Regular)
    (gen : D.EarlierGenerators) (Z : D.Family) (N : J → Totals)
    (raw : SelectiveScan.RawCounts Z N) :
    ∃ P : D.Projection, (P.descend.scan hh).SlotCounts Z N := by
  obtain ⟨d,good⟩ := D.follows_exists
  obtain ⟨P⟩ := D.frontier_exists hg hh g gen d (D.active_identity d)
  let Q : D.Projection := ⟨d,D.ActiveRows d,P.paths,P.lone hh g good⟩
  exact ⟨Q,P.counts hg hh g (Q.descend.scan hh) (fun _ _ _ => rfl) raw⟩

end Reservations.Selection.System

