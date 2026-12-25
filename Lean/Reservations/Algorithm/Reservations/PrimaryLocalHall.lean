import Reservations.TransferCapacity
/-!
# Hall reduction to owner multiplicities in §13

Write w_j for the number of state copies selected at owner j.
The sum over all ordered edges includes each direction, so the
coefficient of w_j w_k m_jk is 1/4 before symmetrizing.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.PathHall
open Finset Classical
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {J : Type} [Fintype J]
abbrev Marks (J : Type) := J × Bool
abbrev Label (J : Type) := J × Bool
abbrev Bill (J : Type) := J → J → Label J → ℝ
abbrev Room (J : Type) := J → Bool → ℝ

def scheme (m : Bill J) (c : Room J) (nn : ∀ j k e, 0 ≤ m j k e)
    (symm : ∀ j k e, m j k e = m k j e) : Routing.Scheme (Marks J) (Label J) where
  weight v w e := m v.1 w.1 e / 2
  capacity v := c v.1 v.2
  nonneg v w e := div_nonneg (nn _ _ _) (by norm_num)
  sym v w e := by rw [symm v.1 w.1]

def selected (S : Finset (Marks J)) (j : J) : Finset Bool := univ.filter (fun C => (j,C) ∈ S)
def copies (S : Finset (Marks J)) (j : J) : ℕ := (selected S j).card

theorem copies_le (S : Finset (Marks J)) (j : J) : copies S j ≤ 2 := by
  simpa [copies] using card_le_univ (selected S j)

def available (b d : ℝ) (w : ℕ) := if w = 0 then 0 else if w = 1 then min b d else b+d

theorem available_le (c : Room J) (S : Finset (Marks J)) (j : J) :
    available (c j false) (c j true) (copies S j) ≤
      ∑ C : Bool, if (j,C) ∈ S then c j C else 0 := by
  have e : (univ : Finset Bool) = {true,false} := by ext b; cases b <;> simp
  by_cases h : (j,true) ∈ S <;> by_cases k : (j,false) ∈ S <;>
    simp [available,copies,selected,e,h,k,filter_insert,filter_singleton,add_comm]

def Fits (m : Bill J) (c : Room J) : Prop :=
  ∀ w : J → ℕ, (∀ j, w j ≤ 2) →
    (∑ j, ∑ k, (w j : ℝ)*(w k : ℝ)*(∑ e, m j k e)/4) ≤
    ∑ j, available (c j false) (c j true) (w j)

theorem entry (m : Bill J) (S : Finset (Marks J)) (j k : J) :
    (∑ C : Bool, ∑ B : Bool, ∑ e : Label J,
      if (j,C) ∈ S ∧ (k,B) ∈ S then m j k e / 2 / 2 else 0) =
      (copies S j : ℝ)*(copies S k : ℝ)*(∑ e, m j k e)/4 := by
  have both (a b : Prop) [Decidable a] [Decidable b] (v : ℝ) :
      (if a ∧ b then v else 0) = if a then (if b then v else 0) else 0 := by
    by_cases p : a <;> simp [p]
  simp only [both,←ite_sum_zero,←sum_div]
  simp only [←sum_filter,sum_const,nsmul_eq_mul,copies,selected]
  ring

theorem sufficient (m : Bill J) (c : Room J) (nn : ∀ j k e, 0 ≤ m j k e)
    (symm : ∀ j k e, m j k e = m k j e) (f : Fits m c) :
    (scheme m c nn symm).Fits := by
  intro S
  refine le_trans ?_ ((f (copies S) (copies_le S)).trans ?_)
  · simp only [Routing.Scheme.demand,scheme]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type (α₁:=Marks J)]
    rw [Fintype.sum_prod_type]
    refine sum_le_sum fun j _ => ?_
    simp_rw [Fintype.sum_prod_type (α₁:=J) (α₂:=Bool)]
    rw [sum_comm]
    refine sum_le_sum fun k _ => ?_
    have hentry := entry m S j k
    simp only [Fintype.sum_prod_type (α₁:=J) (α₂:=Bool)] at hentry
    rw [←hentry]
  · have eq : (∑ v ∈ S, (scheme m c nn symm).capacity v) =
        ∑ j, ∑ C : Bool, if (j,C) ∈ S then c j C else 0 := by
      change (∑ v ∈ S, c v.1 v.2) = _
      rw [← show (∑ v : J × Bool, if v ∈ S then c v.1 v.2 else 0) =
          ∑ j, ∑ C : Bool, if (j,C) ∈ S then c j C else 0 from Fintype.sum_prod_type _]
      rw [←sum_filter]
      simp
    rw [eq]
    exact sum_le_sum fun j _ => available_le c S j
#print axioms sufficient

end Reservations.Selection.System.Transfer.PathHall
