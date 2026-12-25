import Reservations.ProposalJoined
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Successive use of conditional independence
First expose the internal crossing in the cell independently of the witness
and link. Then condition on the connected union to separate every exterior event.
No independence assumption between the two tree events is needed.
-/
noncomputable section
namespace Reservations.Exterior.Proposals
open Finset TSPGap RecursiveTSP.Pricing Exchange Trees Trees.Conditioned
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4800
variable {n : ℕ} {P I U V Q : Shore n} {y : Vec n}
  (μ : TreeDist n y)

theorem prob_same {A B : Finset (Edge n) → Prop}
    (h : ∀ T, IsSpanningTree n T → (A T ↔ B T)) : μ.probEvent A = μ.probEvent B := by
  rw [probEvent_filter,probEvent_filter,sum_filter,sum_filter]
  refine sum_congr rfl fun T _ => ?_
  by_cases zero : μ.prob T = 0
  · simp only [zero,ite_self]
  rw [h T (μ.support_spanningTree T zero)]

theorem prob_nn (A : Finset (Edge n) → Prop) : 0 ≤ μ.probEvent A := by
  rw [probEvent_filter]
  exact sum_nonneg fun T _ => μ.prob_nonneg T

def crossingProb (P U : Shore n) :=
  μ.probEvent (fun T => oneInside P U T ∧ InducesTreeOn P T) /
    μ.probEvent (InducesTreeOn P)

def linkProb (P I V : Shore n) :=
  μ.probEvent (selected P I V) /
    μ.probEvent (fun T => InducesTreeOn P T ∧ InducesTreeOn I T)

theorem crossing_nn (P U : Shore n) : 0 ≤ crossingProb μ P U :=
  div_nonneg (prob_nn μ _) (prob_nn μ _)
theorem link_nn (P I V : Shore n) : 0 ≤ linkProb μ P I V :=
  div_nonneg (prob_nn μ _) (prob_nn μ _)

theorem internal_factor (hμ : IsMaxEntropyLimit μ) (hp : P.Nonempty) (hd : Disjoint I P)
    (pos : 0 < μ.probEvent (InducesTreeOn P)) (U V : Shore n) :
    μ.probEvent (prepared P I U V) = crossingProb μ P U * μ.probEvent (selected P I V) := by
  let W := fun T => connectedCard I T ∧ (betweenEdges V I ∩ T).Nonempty
  have eq (T : Finset (Edge n)) (ht : IsSpanningTree n T) :
      selected P I V T ↔ W T ∧ InducesTreeOn P T := by
    rw [selected,tree_event_card hp ht]
    exact and_comm
  have hsel := prob_same μ eq
  have hpre := prob_same μ (A := prepared P I U V)
    (B := fun T => oneInside P U T ∧ W T ∧ InducesTreeOn P T)
    (fun T ht => and_congr_right fun _ => eq T ht)
  rw [hpre,hsel,crossingProb]
  have h := hμ.condIndep P (oneInside P U) W (inner_determined (Subset.refl _) U)
    (witness_determined hd V) pos
  field_simp at h ⊢
  exact h

theorem exterior_factor (hμ : IsMaxEntropyLimit μ) (hp : P.Nonempty) (hi : I.Nonempty)
    (hd : Disjoint I P) (hv : V ⊆ P) (pos : 0 < μ.probEvent (InducesTreeOn P))
    (joint : 0 < μ.probEvent (fun T => InducesTreeOn P T ∧ InducesTreeOn I T))
    (both : 0 < μ.probEvent (InducesTreeOn (P ∪ I)))
    (U : Shore n) {A : Finset (Edge n) → Prop} [DecidablePred A]
    (ha : OutsideDetermined (P ∪ I) A) :
    μ.probEvent (fun T => prepared P I U V T ∧ A T) =
      μ.probEvent (fun T => InducesTreeOn P T ∧ InducesTreeOn I T) *
      crossingProb μ P U * linkProb μ P I V *
      (onRegion μ (P ∪ I) both).avg (fun T => if A T.val then (1:ℝ) else 0) := by
  have join (T : Finset (Edge n)) (ht : IsSpanningTree n T) (h : prepared P I U V T) :=
    h.2.union ht hp hi hd hv
  have h := hμ.condIndep (P ∪ I) (prepared P I U V) A (prepared_determined hd hv U) ha both
  have he := prob_same μ
    (A := fun T => prepared P I U V T ∧ A T ∧ InducesTreeOn (P ∪ I) T)
    (B := fun T => prepared P I U V T ∧ A T) fun T ht =>
      ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,join T ht h.1⟩⟩
  have he' := prob_same μ
    (A := fun T => prepared P I U V T ∧ InducesTreeOn (P ∪ I) T)
    (B := prepared P I U V) fun T ht => ⟨And.left,fun h => ⟨h,join T ht h⟩⟩
  rw [he,he',internal_factor μ hμ hp hd pos U V] at h
  rw [linkProb,onRegion_event]
  field_simp at h ⊢
  linarith only [h]

end Reservations.Exterior.Proposals
#print axioms Reservations.Exterior.Proposals.exterior_factor
