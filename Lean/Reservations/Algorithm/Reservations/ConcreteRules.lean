import Reservations.RuleBridge
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# The retention rules, read from above, and their pool walls

The retention rules of "When to retain a wall", stated with the present masses of the paid
directions read from above (`aboveKeep`), so that they are local rules of the downward process:

* `FlexOn`: a paid direction is flexible on a split when it has positive mass on both sides;
  `flexDirs`, `flexTotal` (`M_f`), `flexIn` (`m(B)`): the flexible directions at `D` and their
  masses;
* `AdmIn`: the inner sets tested at `D`: sides of `D` (`Admissible.Side`) inside every retained
  member strictly above `D`. This omits the draft's condition on original cells, so rules (ii) and
  (iii) below test at least the draft's admissible sets;
* `RuleI` (`M_f > 1 + e`), `RuleII` (on one split), `RuleIII` (no witness, `M_f ≥ e`, `e ≤ 1`);
  `concreteRule`: their disjunction with enabling conditions, a local rule;
* `canonWall`: at a special wall of the process with a split, the pool wall of the chain pool whose
  directions are the flexible directions at the wall, with `canon_sum_mass`, `canon_sum_in`: its
  masses are the flexible present masses read from above.
-/
noncomputable section
namespace Reservations.Laminar
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open Purchase.Offer.Diagram Hierarchy Multi Wall Matrix
open scoped Classical
set_option maxHeartbeats 4000000

/-- Reindexing a sum over a finset by its enumeration. -/
theorem sum_equivFin_filter {β : Type*} (S : Finset β) (g : β → ℝ) (p : β → Prop) :
    ∑ t ∈ univ.filter (fun t : Fin S.card => p (S.equivFin.symm t).val), g (S.equivFin.symm t).val =
      ∑ b ∈ S.filter p, g b := by
  rw [Finset.sum_filter,Finset.sum_filter,← Finset.sum_coe_sort S (fun b => if p b then g b else 0)]
  exact Equiv.sum_comp S.equivFin.symm (fun b : S => if p b.val then g b.val else 0)

theorem sum_equivFin {β : Type*} (S : Finset β) (g : β → ℝ) :
    ∑ t : Fin S.card, g (S.equivFin.symm t).val = ∑ b ∈ S, g b := by
  rw [← Finset.sum_coe_sort S g]
  exact Equiv.sum_comp S.equivFin.symm (fun b : S => g b.val)

section Rules
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
variable (hn : 0 < n) (C : ChildTrees d)
  (por : Fin (Fintype.card C.Edge + (zeroEdges c T).card) → Label n → ℝ) (root : Fin n)

/-- A split of a wall: an edge of the child tree of the region of the wall. -/
structure WallSplit (D : Finset (Fin n)) where
  R : d.Region
  hR : R.P = D
  a : Fin R.children.card
  a' : Fin R.children.card
  hab : s(a,a') ∈ C.tree R
  hne : a ≠ a'

/-- A paid direction is flexible on the split `s(a,a')` of `R` when it has positive mass on both
sides. -/
def FlexOn (j : Fin (Fintype.card C.Edge)) (b : Bool) (R : d.Region) (a a' : Fin R.children.card) :
    Prop :=
  0 < massIn (paidAdj C j) (paidWeights C por root j) root b (regionSide C R a a') ∧
    0 < massIn (paidAdj C j) (paidWeights C por root j) root b (regionSide C R a' a)

/-- The flexible paid directions at `D` on a split, for the heads of the retention `K'`. -/
def flexDirs (K' : Finset (Fin n) → Prop) (D : Finset (Fin n)) (R : d.Region)
    (a a' : Fin R.children.card) : Finset (Fin (Fintype.card C.Edge) × Bool) :=
  univ.filter fun jb => (starOf hn (keep := K') (paidAdj C jb.1) (paidWeights C por root jb.1)
    root jb.2).val = D ∧ FlexOn C por root jb.1 jb.2 R a a'

/-- The flexible mass `m(B)` at `D`: directions whose opposite cell lies in `B`. -/
def flexIn (K' : Finset (Fin n) → Prop) (D : Finset (Fin n)) (R : d.Region)
    (a a' : Fin R.children.card) (B : Finset (Cities n)) : ℝ :=
  ∑ jb ∈ (flexDirs hn C por root K' D R a a').filter
      (fun jb => Family.lift (sideOf (paidAdj C jb.1) (!jb.2)) ⊆ B),
    massIn (paidAdj C jb.1) (paidWeights C por root jb.1) root jb.2 D

/-- The total flexible mass `M_f` at `D`. -/
def flexTotal (K' : Finset (Fin n) → Prop) (D : Finset (Fin n)) (R : d.Region)
    (a a' : Fin R.children.card) : ℝ :=
  ∑ jb ∈ flexDirs hn C por root K' D R a a',
    massIn (paidAdj C jb.1) (paidWeights C por root jb.1) root jb.2 D

/-- The inner sets tested at `D` for the retention `K'`: sides of `D` inside every member strictly
above `D` retained by `K'`. -/
def AdmIn (K' : Finset (Fin n) → Prop) (D : Finset (Fin n)) (I : Finset (Cities n)) : Prop :=
  Admissible.Side (splitPoint x root) (Family.lift D) (Fin.last n) I ∧
    ∀ E ∈ (ofBands d hn).sets, D ⊂ E → K' E → I ⊆ Family.lift E

/-- **Rule (i)**: on some split, `M_f > 1 + e`. -/
def RuleI (K' : Finset (Fin n) → Prop) (D : Finset (Fin n)) : Prop :=
  ∃ S : WallSplit C D,
    cutSum (splitPoint x root) (Family.lift D) - 1 < flexTotal hn C por root K' D S.R S.a S.a'

/-- **Rule (ii)**, on one split: every tested inner set has a flexible direction with opposite
cell inside it and another with opposite cell outside it and outside `D`. -/
def RuleII (K' : Finset (Fin n) → Prop) (D : Finset (Fin n)) : Prop :=
  ∃ S : WallSplit C D, ∀ I, AdmIn hn root (d := d) K' D I →
    ∃ j ∈ flexDirs hn C por root K' D S.R S.a S.a', ∃ l ∈ flexDirs hn C por root K' D S.R S.a S.a',
      j ≠ l ∧ Family.lift (sideOf (paidAdj C j.1) (!j.2)) ⊆ I ∧
        Family.lift (sideOf (paidAdj C l.1) (!l.2)) ⊆ (Family.lift D ∪ I)ᶜ

/-- **Rule (iii)**: `e ≤ 1`, no tested inner set is a witness, and `M_f ≥ e`. -/
def RuleIII (K' : Finset (Fin n) → Prop) (D : Finset (Fin n)) : Prop :=
  ∃ S : WallSplit C D, cutSum (splitPoint x root) (Family.lift D) ≤ 3 ∧
    (∀ I, AdmIn hn root (d := d) K' D I →
      Admissible.missing (splitPoint x root) (Family.lift D) I ≤
          flexIn hn C por root K' D S.R S.a S.a' I ∧
        ((cutSum (splitPoint x root) (Family.lift D) - 2) - (cutSum (splitPoint x root) I - 2)) / 2
          ≤ flexIn hn C por root K' D S.R S.a S.a' (Family.lift D ∪ I)ᶜ) ∧
    cutSum (splitPoint x root) (Family.lift D) - 2 ≤ flexTotal hn C por root K' D S.R S.a S.a'

/-- **The retention rule**: rules (i), (ii), (iii) with their enabling conditions, each read from
above. -/
def concreteRule (en1 en2 en3 : Finset (Fin n) → Prop) : RetRule n :=
  fun K D => (en1 D ∧ RuleI hn C por root (aboveKeep K D) D) ∨
    (en2 D ∧ RuleII hn C por root (aboveKeep K D) D) ∨
    (en3 D ∧ RuleIII hn C por root (aboveKeep K D) D)

theorem concreteRule_local (en1 en2 en3 : Finset (Fin n) → Prop) :
    (concreteRule hn C por root en1 en2 en3).Local :=
  RetRule.local_of_above (fun D K' => (en1 D ∧ RuleI hn C por root K' D) ∨
    (en2 D ∧ RuleII hn C por root K' D) ∨ (en3 D ∧ RuleIII hn C por root K' D))

end Rules

end Reservations.Laminar
