import CloudExteriorCut
import CloudWallReward
import Reservations.CloudExteriorGeometry
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Each ordered proposal is the conjunction of five exact counts.
The coefficient of its indicator is the rational weighted reward. -/
namespace Reservations.Exterior.Code
open Finset RecursiveTSP.Pricing Paper.Flex TSPGap Trees Paper.SmallCut Paper.Proposals Proposals MetricTSP
open scoped Classical
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400
variable {n : ℕ} {counter : Counter}

def Event.occurrence (E : Event) (n : ℕ) (a b : Pair) (P I U V : Cell) :=
  let F := E.imposeCount n a b (inside P) (size (n+1) P - 1)
  let G := F.imposeCount n a b (inside I) (size (n+1) I - 1)
  let H := G.imposeCount n a b (bridge V I) 1
  let J := H.imposeCount n a b (inward P U) 1
  J.imposeCount n a b (outward P U) 1

theorem Event.occurrence_iff (hn : 2 ≤ n) (E : Event) {P I U V : Cell}
    (hp : Fin.last n ∉ members (n+1) P) (hi : Fin.last n ∉ members (n+1) I)
    (sep : Disjoint (members (n+1) I) (members (n+1) P))
    (hv : members (n+1) V ⊆ members (n+1) P)
    (T : Sample n) (a b : RootLabel n) :
    (E.occurrence n (code a.val) (code b.val) P I U V).Holds T ↔
      E.Holds T ∧ Occurs (sampled T a b) (members (n+1) P)
        (members (n+1) I) (members (n+1) U) (members (n+1) V) := by
  simp only [occurrence,imposeCount_iff hn _ (inside_renders _ P),
    imposeCount_iff hn _ (inside_renders _ I),imposeCount_iff hn _ (bridge_renders _ V I),
    imposeCount_iff hn _ (inward_renders _ P U),imposeCount_iff hn _ (outward_renders _ P U),
    size_eq,occurs_link hp hi sep hv,spans_count hp,spans_count hi,and_assoc]

def proposalTerm (counter : Counter) (n : ℕ) (xs : List ℚ) (l : List Pair)
    (E : Event) (a b : Pair) (z : Scored) :=
  let P := z.2.1
  let I := z.2.2.1
  let U := z.2.2.2.2.1
  let V := z.2.2.2.2.2
  (prizes (n+1) xs z).1 * (E.occurrence n a b P I U V).mass counter n l +
    (prizes (n+1) xs z).2 * (E.occurrence n a b P I V U).mass counter n l

noncomputable def treeProb (l : List (Edge n)) (T : Sample n) : ℝ :=
  ((Trees.treeWeight l T / (∑ S : Sample n, Trees.treeWeight l S) : ℚ):ℝ)

noncomputable def treeMean (l : List (Edge n)) (E : Event) (f : Sample n → ℝ) :=
  ∑ T, if E.Holds T then treeProb l T * f T else 0

noncomputable def rowValue (x : Vec n) (G : Edges n) (d : Arguments n) : ℝ :=
  d.1 * realizedScore x G d.2.1 d.2.2.1 d.2.2.2.1 d.2.2.2.2.1 d.2.2.2.2.2

def GoodRow (n : ℕ) (d : Arguments (n+1)) :=
  Fin.last n ∉ d.2.1 ∧ Fin.last n ∉ d.2.2.1 ∧ Disjoint d.2.2.1 d.2.1 ∧
    d.2.2.2.2.1 ⊆ d.2.1 ∧ d.2.2.2.2.2 ⊆ d.2.1 ∧ Disjoint d.2.2.2.2.1 d.2.2.2.2.2

theorem proposalTerm_eq (spec : Counts counter) (hn : 2 ≤ n) (xs : List ℚ)
    (l : List (Edge n)) (E : Event) (a b : RootLabel n) (z : Scored)
    (h : GoodRow n (unpack (n+1) z)) :
    (proposalTerm counter n xs (l.map code) E (code a.val) (code b.val) z:ℝ) =
      treeMean l E (fun T => rowValue (edgeVec (n+1) xs) (sampled T a b) (unpack (n+1) z)) := by
  let P := members (n+1) z.2.1
  let I := members (n+1) z.2.2.1
  let U := members (n+1) z.2.2.2.2.1
  let V := members (n+1) z.2.2.2.2.2
  change Fin.last n ∉ P ∧ Fin.last n ∉ I ∧ Disjoint I P ∧ U ⊆ P ∧ V ⊆ P ∧ Disjoint U V at h
  obtain ⟨hp,hi,sep,hu,hv,off⟩ := h
  have lhs := congrArg Prod.fst (prizes_eq (n+1) xs z)
  have rhs := congrArg Prod.snd (prizes_eq (n+1) xs z)
  dsimp only at lhs rhs
  simp only [proposalTerm,Event.mass_eq spec,Rat.cast_add,Rat.cast_mul,lhs,rhs,Rat.cast_sum,
    Finset.mul_sum,←Finset.sum_add_distrib,treeMean]
  refine Finset.sum_congr rfl fun T _ => ?_
  simp only [Event.occurrence_iff hn E hp hi sep hu,Event.occurrence_iff hn E hp hi sep hv,
    treeProb,rowValue,realizedScore,proposed,pole,unpack,apply_ite (fun q : ℚ => (q:ℝ)),Rat.cast_zero]
  by_cases ht : E.Holds T
  · by_cases yes : Occurs (sampled T a b) P I U V
    · have no := not_flipped hp hi sep hu hv off yes
      simp only [P,I,U,V] at yes no
      simp [ht,yes,no]
      <;> ring
    · by_cases rev : Occurs (sampled T a b) P I V U <;>
        simp only [P,I,U,V] at yes rev <;> simp [ht,yes,rev] <;> ring
  simp [ht]

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.proposalTerm_eq
