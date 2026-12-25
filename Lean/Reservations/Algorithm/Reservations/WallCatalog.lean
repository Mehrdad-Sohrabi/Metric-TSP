import Reservations.WallWidePool
import Reservations.ConcreteRules
import Reservations.CutRewrite
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Assemble a common list of pool columns and charge each test-based
wall once. Several successful tests at the same wall can use different
splits without multiplying the wall's supplementary price. -/
noncomputable section
namespace Reservations.Laminar.ChainWalls
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open Purchase.Offer.Diagram Hierarchy Multi Wall Matrix
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 8200

section Finite
variable {B α : Type}

def lists (w : Finset B) {m : ℕ} (walls : Fin m → B) : Prop :=
  ∀ b ∈ w, ∃ i, walls i = b

theorem gather (X : Finset α) (goal : α → ∀ m : ℕ, (Fin m → B) → Prop)
    (ready : ∀ i ∈ X, ∃ w : Finset B, ∀ (m : ℕ) (walls : Fin m → B),
      lists w walls → goal i m walls) :
    ∃ (m : ℕ) (walls : Fin m → B), ∀ i ∈ X, goal i m walls := by
  let w := fun i : X => (ready i.val i.property).choose
  let S := univ.biUnion w
  let walls := fun j : Fin S.card => (S.equivFin.symm j).val
  refine ⟨S.card,walls,fun i hi => (ready i hi).choose_spec S.card walls ?_⟩
  intro b hb
  have found : b ∈ S := mem_biUnion.mpr ⟨⟨i,hi⟩,mem_univ _,hb⟩
  refine ⟨S.equivFin ⟨b,found⟩,?_⟩
  simp only [walls,Equiv.symm_apply_apply]

end Finite

/-- Each key contributes at most once for each wall. This argument
also handles keys missing from the actual set of tests. -/
theorem key_sum {n : ℕ} {x : Vec n} {root : Fin n} (z : ℝ) {Q : Type}
    (keys : Finset (Q × Finset (Cities n))) (X : Finset (Piece n))
    (loc : Fin X.card → Q) (price : Fin X.card → ℝ)
    (fee : Piece n → ℝ) (nonneg : ∀ i, 0 ≤ price i) (nn : ∀ D, 0 ≤ fee D)
    (free : ∀ D ∈ X, root ∉ D)
    (pay : ∀ i, price i * ((cutSum x (X.equivFin.symm i).val - 2) / 2) ≤
      fee (X.equivFin.symm i).val) :
    ∃ wall : Q × Finset (Cities n) → ℝ, (∀ k, 0 ≤ wall k) ∧
      (∀ i, price i ≤ wall (loc i,Family.lift (X.equivFin.symm i).val)) ∧
      (∑ k ∈ keys, bigWall x root z k.2 (wall k) * PrimaryFlow.Program.volumeCap x root z k.2) ≤
        ∑ D ∈ X, fee D := by
  let key := fun i => (loc i,Family.lift (X.equivFin.symm i).val)
  let payAt := fun (k : Q × Finset (Cities n)) i => if key i = k then price i else 0
  let wall := fun k => ∑ i, payAt k i
  have ge k i : 0 ≤ payAt k i := ite_nonneg (nonneg i) le_rfl
  refine ⟨wall,fun k => sum_nonneg fun i _ => ge k i,?_,?_⟩
  · intro i
    have p : payAt (key i) i = price i := ite_eq_left rfl
    exact p.symm.trans_le (single_le_sum (fun j _ => ge (key i) j) (mem_univ i))
  let unit := fun i => bigWall x root z (key i).2 (price i) *
    PrimaryFlow.Program.volumeCap x root z (key i).2
  have calcKey (k : Q × Finset (Cities n)) : bigWall x root z k.2 (wall k) * PrimaryFlow.Program.volumeCap x root z k.2 =
      ∑ i, if key i = k then unit i else 0 := by
    unfold wall bigWall
    split
    · rename_i up
      rw [sum_mul]
      refine sum_congr rfl fun i _ => ?_
      by_cases eq : key i = k
      · subst k
        simp [unit,bigWall,payAt,up]
      simp [payAt,eq]
    rename_i down
    rw [zero_mul]
    symm
    refine sum_eq_zero fun i _ => ?_
    split
    · rename_i eq
      subst k
      simp [unit,bigWall,down]
    rfl
  simp_rw [calcKey]
  rw [sum_comm,← sum_equivFin X fee]
  refine sum_le_sum fun i _ => ?_
  rw [sum_ite_eq]
  split
  swap
  · exact nn _
  have iden : cutSum (splitPoint x root) (key i).2 = cutSum x (X.equivFin.symm i).val :=
    cutSum_splitPoint_lift root _ (free _ (X.equivFin.symm i).property)
  unfold unit bigWall
  split
  · unfold PrimaryFlow.Program.volumeCap
    refine le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (nonneg i)) ?_
    rw [iden]
    exact pay i
  rw [zero_mul]
  exact nn _

end Reservations.Laminar.ChainWalls
#print axioms Reservations.Laminar.ChainWalls.key_sum
