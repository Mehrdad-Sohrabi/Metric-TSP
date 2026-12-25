import Reservations.CloudJointProgram
import Reservations.CloudCycleDynamic
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! In a family separated by path cuts, the test uses the opposite
member precisely when the preceding graph already reaches the path
of the primary member. This choice is allowed to change after deletions. -/
noncomputable section
namespace Reservations.Manuscript.Sparse.Shore.Quoted
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Assembly Discount.Cutoff Triangle
set_option maxHeartbeats 2300000
set_option maxRecDepth 9800
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {S : Finset (Fin L.m)} {pay : Fin L.m → ℝ}
  (H : Quoted W pay S) (full : ∀ R, (L.localPlan R).Full)
  (hT : Bands.Greedy L.priorityKey T)
  (cuts : PathCuts L T S) (F : Finset (Fin L.m))
  (own : ∀ i ∈ S, PrimaryOwn L F i)

def testedSites (A : Finset (Fin L.m)) :=
  univ.filter fun i => if revertSide L T S A (H.batch.ext full) F i then i ∉ F else i ∈ F

theorem tested_eq (A : Finset (Fin L.m)) (i : Fin L.m) :
    (if i ∈ H.testedSites full F A then L.V i else L.U i) =
    (if revertSide L T S A (H.batch.ext full) F i then otherEnd L F i else primaryEnd L F i) := by
  by_cases m : revertSide L T S A (H.batch.ext full) F i <;>
    by_cases f : i ∈ F <;> simp [testedSites,m,f,otherEnd,primaryEnd]

def splitTrees : H.batch.Network full 0.025 where
  hh := by constructor <;> norm_num
  apart := H.apart full
  side := H.testedSites full F
  prior := fun A => prereq L T S A (H.batch.ext full) F
  side_stable := by
    intro A C j eq i lev
    simp only [testedSites,mem_filter,mem_univ,true_and,
      revertSide_stable (S:=S) (T:=T) (ext:=H.batch.ext full) (F₀:=F) eq lev]
  prior_stable := fun _ _ _ eq => prereq_stable eq
  order := fun _ sub => prereq_order cuts sub (H.ends full sub) F
  accessible := by
    intro A sub i hi
    rw [H.tested_eq full F A i]
    exact dynamic_reach hT (full _) (H.far i (sub hi)) (own i (sub hi))
      (H.ends full sub) sub hi

include H full hT cuts in
theorem spine_bound (stay : ∀ i ∈ S, Stayed L i)
    (hc : IsMetric c) (hn : 2 ≤ n) (unit : lpCost c x = 1) :
    (∑ i ∈ S, pay i) ≤ 2.68 * connectorRoom W := by
  obtain ⟨F,own⟩ := own_primary full H.far H.regular
  refine (H.splitTrees full hT cuts F own).pays hc hT hn unit ?_
  exact fun A _ => H.settled_fee hc hT stay (H.testedSites full F A)

end Reservations.Manuscript.Sparse.Shore.Quoted
#print axioms Reservations.Manuscript.Sparse.Shore.Quoted.spine_bound
