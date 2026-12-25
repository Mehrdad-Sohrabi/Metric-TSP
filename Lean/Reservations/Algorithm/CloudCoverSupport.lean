import CloudCoverPlaced

/-! Enlarging the available column family. A proof of the budget for
the prescribed split choices already suffices for a list containing
all admissible witnesses. No injectivity or uniqueness is required. -/
noncomputable section
namespace Reservations.Paper.DirectedLP
open Finset Classical TSPGap Cover Multi Hierarchy Wall Purchase Purchase.Offer Matrix
set_option maxHeartbeats 1700000
set_option maxRecDepth 8600

section
variable {R C B : Type} [Fintype C] [Fintype B] [Fintype R]

def push (f : C → B) (x : C → ℝ) (j : B) := ∑ i, if f i = j then x i else 0

theorem push_score (f : C → B) (x : C → ℝ) (y : B → ℝ) :
    y ⬝ᵥ push f x = (y ∘ f) ⬝ᵥ x := by
  simp only [push,dotProduct,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  simp

def Funded (M : Matrix R C ℝ) (rhs : R → ℝ) (price : C → ℝ)
    (ok : (R → ℝ) → Prop) (cap : ℝ) :=
  ∀ y ∈ TDI.packing M price, ok y → ∃ x : C → ℝ, 0 ≤ x ∧
    (∀ i, 0 < y i → rhs i ≤ (M *ᵥ x) i) ∧ price ⬝ᵥ x ≤ cap

theorem Funded.expand {M : Matrix R C ℝ} {N : Matrix R B ℝ}
    {rhs : R → ℝ} {price : C → ℝ} {cost : B → ℝ}
    {ok : (R → ℝ) → Prop} {cap : ℝ} (h : Funded M rhs price ok cap)
    (f : C → B) (eq : ∀ i j, N i (f j) = M i j) (cheaper : ∀ j, cost (f j) ≤ price j) :
    Funded N rhs cost ok cap := by
  intro y hy hvalid
  have legal : y ∈ TDI.packing M price := by
    refine ⟨hy.1,fun j => ?_⟩
    have e : (y ᵥ* M) j = (y ᵥ* N) (f j) := by simp [vecMul,dotProduct,eq]
    exact e.le.trans ((hy.2 _).trans (cheaper _))
  obtain ⟨x,hx,meet,paid⟩ := h y legal hvalid
  refine ⟨push f x,fun j => ?_,fun i pos => ?_,?_⟩
  · exact sum_nonneg fun i _ => ite_nonneg (hx i) le_rfl
  · change rhs i ≤ N i ⬝ᵥ push f x
    rw [push_score,show N i ∘ f = M i from funext (eq i)]
    exact meet i pos
  · rw [push_score]
    exact le_trans (sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (cheaper j) (hx j))) paid

end

variable {n : ℕ} {I P C A J : Type} [PartialOrder P] [DecidableEq P] [Fintype P]
  [Fintype C] [Fintype I] [DecidableEq I] [Fintype A] [Fintype J]
  {V : P → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  {H : Cells (Cities n) V} {F : Offer n I P C} {D : Diagram F H}
  {S : ∀ i, Finset (Test (V i))} {c : Edge n → ℝ} {cap : ℝ}

def Supported (F : Offer n I P C) (H : Cells (Cities n) V)
    (S : ∀ i, Finset (Test (V i))) (c : Edge n → ℝ) (cap : ℝ) :=
  Funded (incidence S (F.arcs H) F.target) (demand S) (Diagram.costs F c) Multi.Laminar cap

private theorem inr_arcs (Z : A → AuxCol n I P) (q : P) (a : A) :
    (F.withAux Z).arcs H q (.inr a) =
      if q = (Z a).room then H.project q (Z a).edge else none := by
  simp only [Offer.arcs,Cells.arcs]
  split
  · rename_i yes
    rw [if_pos (show q = (Z a).room from yes)] <;> rfl
  · rename_i no
    rw [if_neg (show q ≠ (Z a).room from no)]

theorem Supported.extend (X : J → Special D) (Y : A → Placed D)
    (covered : ∀ j, ∃ a, (Y a).wall = X j)
    (h : Supported (F.withAux (fun j => (X j).col c)) H S c cap) :
    Supported (F.withAux (fun a => (Y a).col c)) H S c cap := by
  choose g hg using covered
  unfold Supported at *
  rw [Placed.arcs,Placed.target,Placed.costs]
  apply h.expand (Sum.map id g)
  · intro i j
    cases j with
    | inl j => cases i <;> rfl
    | inr j =>
      cases i with
      | inl r =>
        change Test.coeff ((F.withAux (fun a => (Y a).wall.col c)).arcs H r.1 (.inr (g j))) r.2.val =
          Test.coeff ((F.withAux (fun j => (X j).col c)).arcs H r.1 (.inr j)) r.2.val
        rw [inr_arcs,inr_arcs,hg]
      | inr q => rfl
  · intro j
    cases j with
    | inl j => exact le_rfl
    | inr j =>
      change (Buy.auxiliary ((Y (g j)).wall.split c)).value c ≤
        (Buy.auxiliary ((X j).split c)).value c
      rw [hg]

end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.Supported.extend
