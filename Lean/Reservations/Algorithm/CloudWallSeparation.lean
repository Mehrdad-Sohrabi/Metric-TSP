import CloudWallCap
import Reservations.CloudJointDistant
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # The two residual classes can be tested without a choice of scene

For a positive unfocused site the two anchors agree at the top of the
band precisely in the near class. Otherwise the later separation theorem
gives the required step. Only the final-contact classes remain to be tested.
-/
noncomputable section
namespace Reservations.Manuscript.Sparse.Shore
open RecursiveTSP.Price RecursiveTSP.Pricing Paths.Graphic
open TSPGap RecursiveTSP Assembly Finset Classical Grid Bands.Schedules
open Discount.Cutoff Spokes Matching Route Bands.Residual
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 10900
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)}
  {W : Realized L T} {pay : Fin L.m → ℝ} {i : Fin L.m}
  {U : Piece (n+1)}

theorem same_anchor (far : farClass L i) (full : (L.localPlan (L.site i)).Full)
    (endAt : U ∈ (L.step i).ends) (X Y : L.Anchor i U (anchorMass L i)) :
    X.A = Y.A :=
  (anchor_exists far full endAt).unique ⟨X.final,X.heavy⟩ ⟨Y.final,Y.heavy⟩

variable (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (full : ∀ R, (L.localPlan R).Full) (P : Prices W pay)
    (X : L.Anchor i (L.U i) (anchorMass L i)) (Y : L.Anchor i (L.V i) (anchorMass L i))
    (pos : 0 < pay i) (off : ¬Focused L i)
include hc hT full P pos off

theorem near_iff : i ∈ nearSites L pay ↔ part L (top L i) X.A = part L (top L i) Y.A := by
  have far := (P.pending i pos).2.2.1
  constructor
  · intro hi
    obtain ⟨tr⟩ := lifted_of_not_distant hc hT full P pos off (mem_filter.mp hi).2
    rw [same_anchor far (full _) (mem_insert_self ..) X tr.X,
      same_anchor far (full _) (mem_insert_of_mem (mem_singleton_self _)) Y tr.Y,tr.ex,tr.ey]
  intro eq
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,pos,off⟩,.inr ?_⟩
  rintro ⟨A,B,ne,_⟩
  apply ne
  rw [same_anchor far (full _) (mem_insert_self ..) A X,
    same_anchor far (full _) (mem_insert_of_mem (mem_singleton_self _)) B Y,eq]

theorem regular_iff :
    i ∈ regularSites L pay ↔ part L (top L i) X.A ≠ part L (top L i) Y.A ∧ ¬exception L i := by
  rw [ne_eq,← near_iff hc hT full P X Y pos off]
  simp only [regularSites,distant,fragmented,nearSites,mem_filter,mem_univ,pos,off,
    true_and,not_false_eq_true,not_or,not_not,and_assoc]
end Reservations.Manuscript.Sparse.Shore
#print axioms Reservations.Manuscript.Sparse.Shore.near_iff
#print axioms Reservations.Manuscript.Sparse.Shore.regular_iff
