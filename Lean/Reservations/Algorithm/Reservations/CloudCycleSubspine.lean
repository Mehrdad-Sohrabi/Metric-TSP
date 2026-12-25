import Reservations.CloudCycleSpine
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Restricting contact paths to a designated subfamily. -/
noncomputable section
namespace Reservations.Manuscript.Sparse.Triangle
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Assembly Discount.Cutoff Bands.Residual RecursiveTSP.Price.Exposure
open Route
set_option maxHeartbeats 2400000
set_option maxRecDepth 9600
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {R : d.Region} {i j : Fin L.m} {U V X Y Z : Piece (n+1)}
  {A S : Finset (Fin L.m)} {T : Labels (n+1)} {W : Realized L T} {pay : Fin L.m → ℝ}
  {u v : Fin (n+1)} {e : Label (n+1)}

def subspine (L : d.Schedules hx) (T : Labels (n+1)) (i : Fin L.m) (F : Finset (Piece (n+1))) : Labels (n+1) :=
  (T ∩ L.lowPrefix (Route.top L i)).filter fun e =>
    ∃ U ∈ F, ∃ V ∈ F, ∃ u ∈ U, ∃ v ∈ V,
      (edgeGraph (T ∩ L.lowPrefix (Route.top L i))).Reachable u v ∧
      ¬ (edgeGraph (T.erase e)).Reachable u v

variable {F : Finset (Piece (n+1))}

theorem subspine_tree : subspine L T i F ⊆ T ∩ L.lowPrefix (Route.top L i) :=
  filter_subset _ _

theorem subspine_sub (sub : F ⊆ contacts L i) : subspine L T i F ⊆ spine L T i := by
  intro e he
  obtain ⟨h,U,hU,V,hV,ch⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨h,U,sub hU,V,sub hV,ch⟩

theorem subspine_reach (hT : Bands.Greedy L.priorityKey T)
    (hU : U ∈ F) (hV : V ∈ F) (hu : u ∈ U) (hv : v ∈ V)
    (path : (edgeGraph (L.lowPrefix (Route.top L i))).Reachable u v) :
    (edgeGraph (subspine L T i F)).Reachable u v := by
  rw [← hT.prefix_reach _ (L.lowPrefix_down (top_band L i).pos)] at path
  exact CutTree.prune (isAcyclic_edgeGraph_of_isSpanningTree hT.tree) inter_subset_left path
    (fun _ h cut => mem_filter.mpr ⟨h,_,hU,_,hV,_,hu,_,hv,path,cut⟩)


end Reservations.Manuscript.Sparse.Triangle
#print axioms Reservations.Manuscript.Sparse.Triangle.subspine_reach
