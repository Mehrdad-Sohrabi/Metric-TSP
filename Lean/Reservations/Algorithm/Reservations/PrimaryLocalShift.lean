import Reservations.PrimaryLocalWords
import Reservations.PaperZeroSolve

/-!
# The isolated-state adjustment and available capacities in §13

Only the average allowance Λ, the shift ρ and the eligible live
mass enter the calculation. A proof of the smaller eligible bound
is needed precisely when Λ falls below 768. We use η=ρ/Λ and
allocate a separate pair of capacities only at path vertices.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.TwoFlows
open Finset Parity LocalBits Classical
set_option maxHeartbeats 2300000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J} (Z : D.Family) (raw : J → ℕ) (q : D.SinglePair j)

def rho : ℝ := 443 + debit q - designation q
def allowance (p : ℕ) : ℝ :=
  2112 + debit q + (sourceTarget q p).α + 2*(sourceTarget q p).β - p

theorem rho_pos : 0 < rho q := by
  unfold rho
  linarith only [(debit_range q).1,(designation_range q).2]

theorem residual (n : ℕ) (C : Bool) :
    price q n C - n = if C then allowance q n + rho q else allowance q n - rho q := by
  cases C <;> simp only [price,allowance,rho,Bool.false_eq_true,↓reduceIte] <;> ring

def shift : J → ℝ := fun i => match Z i with
 | .single p => min (2/3) (max 0 (rho p / allowance p (firstCount p (raw i))))
 | _ => 0

def reserved (i : J) (C : Bool) : ℝ :=
  if representedPath D i then
    match Z i with
    | .single p => let n := firstCount p (raw i); max 0 (price p n C - n)
    | _ => 0
  else 0

theorem nonnegative (i : J) (C : Bool) : 0 ≤ reserved Z raw i C := by
  unfold reserved
  split
  · split <;> first | exact le_max_left _ _ | exact le_rfl
  exact le_rfl

theorem range (i : J) : 0 ≤ shift Z raw i ∧ shift Z raw i ≤ 2/3 := by
  unfold shift
  split
  · exact ⟨le_min (by norm_num) (le_max_left ..),min_le_left ..⟩
  norm_num

def reset (T : ZeroData Z) : ZeroData Z := { T with η := shift Z raw, shift := range Z raw }

/-- Scalar checks at a single ordinary type-one owner. -/
def Individual : Prop :=
  ∀ j (q : D.SinglePair j), Z j = .single q → ¬D.pairedChild j →
    (incident D j ∨ D.Represented (row q)) →
    let L := allowance q (firstCount q (raw j))
    (representedPath D j → rho q ≤ L) ∧
    (¬representedPath D j → 3*rho q ≤ 2*L ∧ (768 ≤ L ∨ ZeroData.Limit Z j L))

theorem shift_eq (hz : Z j = .single q) (bound : 3*rho q ≤ 2*allowance q (firstCount q (raw j))) :
    shift Z raw j = rho q / allowance q (firstCount q (raw j)) := by
  have pos := rho_pos q
  have up : 0 < allowance q (firstCount q (raw j)) := by linarith only [bound,pos]
  unfold shift
  rw [hz]
  dsimp only
  rw [max_eq_right (div_nonneg pos.le up.le),min_eq_right ((div_le_iff₀ up).mpr (by linarith))]

theorem isolated (T : ZeroData Z) (hz : Z j = .single q)
    (bound : 3*rho q ≤ 2*allowance q (firstCount q (raw j))) (C : Bool) :
    allowance q (firstCount q (raw j)) * (reset Z raw T).factor j C =
    price q (firstCount q (raw j)) C - firstCount q (raw j) := by
  have pos := rho_pos q
  have up : 0 < allowance q (firstCount q (raw j)) := by linarith only [bound,pos]
  rw [residual]
  simp only [ZeroData.factor,reset,shift_eq Z raw q hz bound]
  cases C <;> simp only [Bool.false_eq_true,↓reduceIte] <;> field_simp

theorem price_test (T : ZeroData Z) (h : Individual Z raw) :
    (reset Z raw T).PriceTest raw (reserved Z raw) := by
  intro i p hz hp act n
  have st := h i p hz hp act
  constructor
  · intro path C
    have pos : 0 ≤ price p n C - n := by
      have m : rho p ≤ allowance p n := st.1 path
      rw [residual]
      split <;> linarith only [m,rho_pos p]
    simp only [reserved,ite_eq_left path,hz]
    exact max_le pos le_rfl
  intro open'
  obtain ⟨bound,cap⟩ := st.2 open'
  let M := min 768 (allowance p n)
  have pos : 0 ≤ allowance p n := by
    have a : 3*rho p ≤ 2*allowance p n := bound
    linarith only [a,rho_pos p]
  refine ⟨M,le_min (by norm_num) pos,?_,fun C => ?_⟩
  · by_cases hi : 768 ≤ allowance p n
    · exact .inl (min_eq_left hi)
    right
    rw [show M = allowance p n from min_eq_right (le_of_not_ge hi)]
    exact cap.resolve_left hi
  rw [reserved,ite_eq_right open',add_zero]
  exact le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _)
    ((reset Z raw T).factor_bounds i C).1) (isolated Z raw p T hz bound C).le

#print axioms price_test
end Reservations.Selection.System.Transfer.TwoFlows
