import Reservations.OnFlowsPrice

/-!
# The strict stopping test for restoring a lost label
A positive payment forces the split mass between the surviving part of
the inner shore and the complement of the entire tail and that shore
to be strictly below one. The strict comparison uses the same open
threshold as the sweep.
-/
noncomputable section
namespace Reservations.Purchase.Offer.PrimaryFlow
open Finset TSPGap Cover Hierarchy Multi Wall Matrix Twins
open scoped Classical
set_option maxHeartbeats 2000000

variable {n : ℕ} {I P C : Type} [PartialOrder P] {V : P → Type}
   {F : Offer n I P C} {H : Cells (Cities n) V} {x c : Edge n → ℝ} {s : I → ℝ}
   [Fintype I] [DecidableEq I] [∀ q, DecidableEq (V q)] [Fintype C]
   (A : PrimaryFlow F x c s) (D : Diagram F H)
   {S : ∀ q, Finset (Test (V q))} {z : ℝ} {y : Rows S ⊕ Dir I → ℝ}

/-- Necessary conditions for a positive purchase of a restoration. -/
def Payable (l : LabelPart n I) : Prop :=
  ∃ q, ∃ X : Test (V q), X.Valid (D.adj q) ∧ X.wallSize = 1 ∧ l ∈ A.losses H X ∧
    pairSum (splitPoint x F.root) (H.expand X.inside \ D.tail l.1)
      (D.tail l.1 ∪ (H.expand X.inside \ D.tail l.1))ᶜ < 1

theorem Payable.positive {A : PrimaryFlow F x c s} {D : Diagram F H} {l}
    (hp : A.Payable D l) : 0 < A.weight l := by
  obtain ⟨q,X,_,_,loss,_⟩ := hp
  exact (mem_filter.mp loss).2.1

namespace Program
variable {A} (Q : A.Program H S z y) [Fintype P] [LinearOrder Q.events]

theorem payable (vir : D.Virtual) (lam : D.Nested) (ok : ∀ q X, X ∈ S q ↔ X.Valid (D.adj q))
    (hx : x ∈ subtourLP n) (hz : z ∈ Set.Ioo (0:ℝ) 1)
    (ord : Q.Ordered D) {t : Q.events} {l : LabelPart n I}
    (hl : t.val.2 = .inl l) (pos : 0 < Q.scan.buy t) : A.Payable D l := by
  have lo := Q.floor D vir lam ok hx hz ord hl pos
  have hi := Q.scan.stop pos
  have sub : Q.scan.through Q.scan.buy t
        (fun b => ¬ group D (D.tail l.1) b ∧ Q.scan.enters (Q.scan.row t) b) ≤
      Q.scan.through Q.scan.buy t (Q.scan.enters (Q.scan.row t)) := by
    unfold Heads.Scan.through
    refine sum_le_sum fun u _ => ?_
    split_ifs with h h'
    · exact le_rfl
    · exact absurd ⟨h.1,h.2.2⟩ h'
    · exact Q.scan.nonneg u
    exact le_rfl
  have product := lo.trans ((add_le_add le_rfl sub).trans hi)
  have gt : 1 < factor z := by
    unfold factor
    rw [Retention.threshold]
    exact (one_lt_inv₀ (by linarith [hz.2])).mpr (by linarith [hz.1])
  have strict : pairSum (splitPoint x F.root) (inner H t.val.1 \ D.tail l.1)
        (D.tail l.1 ∪ (inner H t.val.1 \ D.tail l.1))ᶜ < 1 := by
    by_contra! ge
    exact gt.not_ge ((le_mul_of_one_le_right (zero_le_one.trans gt.le) ge).trans product)
  obtain ⟨⟨⟨q,X⟩,b⟩,hy,one,off⟩ := t
  simp only at hl
  subst hl
  exact ⟨q,X.val,(ok q _).mp X.property,one,off,strict⟩

end Program
end Reservations.Purchase.Offer.PrimaryFlow
#print axioms Reservations.Purchase.Offer.PrimaryFlow.Program.payable
