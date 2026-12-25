import Reservations.ScanMatrix
import Reservations.LostVolume

/-! # Recoverable contributions at a wall indexed by physical labels -/
noncomputable section
namespace Reservations.Purchase.Offer.PrimaryFlow
open Finset TSPGap Cover Hierarchy Multi Wall Matrix Twins
open scoped Classical
set_option maxHeartbeats 1800000
variable {n : ℕ} {I P C : Type} {F : Offer n I P C}
   {x c : Edge n → ℝ} {s : I → ℝ}
   [Fintype I] (A : PrimaryFlow F x c s)

abbrev LabelPart (n : ℕ) (I : Type) := Dir I × Purchase.Pair n
def weight (l : LabelPart n I) := A.a l.1 l.2.1 l.2.2

theorem admissible {l : LabelPart n I} (hl : 0 < A.weight l) :
    F.admits .extra l.2.1 l.2.2 := by
  have h := single_le_sum (s := univ) (fun d _ => A.nn d l.2.1 l.2.2) (mem_univ l.1)
  have ht := hl.trans_le (h.trans (A.split l.2.1 l.2.2))
  apply A.extras
  · intro he
    simp [he,cleared] at ht
  · intro he
    simp [he,cleared] at ht

def column (l : LabelPart n I) : C :=
  if h : 0 < A.weight l then (A.admissible h).choose
  else (A.extras F.root.castSucc (Fin.last n) (Fin.castSucc_ne_last _) (Fin.castSucc_ne_last _)).choose

theorem column_eq {l : LabelPart n I} (hl : 0 < A.weight l) :
    F.scope (A.column l) = .extra ∧ F.edge (A.column l) = l.2 := by
  rw [column,dite_eq_left hl]
  exact (A.admissible hl).choose_spec

variable [PartialOrder P] {V : P → Type} (H : Cells (Cities n) V)
    [DecidableEq I] [∀ q, DecidableEq (V q)]

def losses {q : P} (X : Test (V q)) : Finset (LabelPart n I) :=
  univ.filter fun l => 0 < A.weight l ∧ l.1 ∈ F.owned q ∧
    l.2.1 ∈ H.expand X.inside ∧ l.2.2 ∉ H.expand X.outside

omit [∀ q, DecidableEq (V q)] in
theorem exactly {q : P} (X : Test (V q)) :
    (∑ l ∈ A.losses H X, A.weight l) = A.removed H X := by
  rw [losses,sum_filter,Fintype.sum_prod_type,removed,lost]
  have pair (f : Purchase.Pair n → ℝ) : ∑ a, f a = ∑ h, ∑ t, f (h,t) :=
    Fintype.sum_prod_type f
  simp only [pair,weight]
  rw [sum_comm]
  have all {D : Type} [Fintype D] (B : Finset D) (f : D → ℝ) :
      (∑ i ∈ B, f i) = ∑ i, if i ∈ B then f i else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [all (H.expand X.inside)]
  refine sum_congr rfl fun h _ => ?_
  rw [sum_comm,all (H.expand X.outside)ᶜ,ite_sum_zero]
  refine sum_congr rfl fun t _ => ?_
  rw [all (F.owned q)]
  simp only [ite_sum_zero]
  refine sum_congr rfl fun d _ => ?_
  have hh := A.nn d h t
  simp only [mem_compl]
  split_ifs <;> grind

theorem entry {q : P} (X : Test (V q)) {l : LabelPart n I} (hl : l ∈ A.losses H X) :
    Test.coeff (F.arcs H q (A.column l)) X = 1 := by
  obtain ⟨hw,_,hh,ht⟩ := (mem_filter.mp hl).2
  obtain ⟨hs,he⟩ := A.column_eq hw
  simp only [arcs,Cells.arcs,hs,Scope.counts,↓reduceIte,he]
  rw [H.local_coeff]
  simp [Test.coeff,hh,ht]

omit [PartialOrder P] [DecidableEq I] in
theorem same_cost {l : LabelPart n I} (hl : 0 < A.weight l) :
    Diagram.costs F c (A.column l) = p*twinCost c F.root s(l.2.1,l.2.2) := by
  obtain ⟨hs,he⟩ := A.column_eq hl
  rw [F.priced_extra c _ hs,he]

end Reservations.Purchase.Offer.PrimaryFlow
