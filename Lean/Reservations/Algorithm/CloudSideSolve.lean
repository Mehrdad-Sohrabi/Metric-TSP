import CloudSideCosts
import PaperLib.Optimization.LinearProgramming.EllipsoidLP

/-!
# Running the certified exact LP optimizer on each triple

The optimizer is only required to succeed on systems admitting a feasible
shore. Each such system has objective bounded below by zero. The output
on all other systems may be discarded by the side test.
-/
namespace Reservations.Paper.SmallCut
open Cslib.Complexity PaperLib.Optimization.EllipsoidLP Matrix
open Finset TSPGap Admissible MetricTSP
set_option maxHeartbeats 1400000

def asRow (q : Record) : LinearInequality := ⟨q.1,q.2⟩

def solve (p : LPJob) : List ℚ :=
  (lpMinimize p.1.1 (p.1.2.map asRow) p.2).getD []

def smallSides (n r : ℕ) (D : List ℕ) (xs : List ℚ) :=
  candidates solve n r D xs

theorem matrix_iff {m : ℕ} (rows : List Record) (v : Fin m → ℝ) :
    ((LPFeasibility.matrix (rows.map asRow) m).map (Int.cast : ℤ → ℝ) *ᵥ v ≤
      fun i => (LPFeasibility.rhs (rows.map asRow) i : ℝ)) ↔
      ∀ q ∈ rows, satisfies v q := by
  constructor
  · intro h q hq
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hq
    have hh := h ⟨i,by simpa using hi⟩
    simpa only [mulVec,dotProduct,map_apply,LPFeasibility.matrix,of_apply,LPFeasibility.rhs,
      List.getElem_map,asRow,satisfies,evaluate] using hh
  intro h i
  have hi : i.val < rows.length := by simpa using i.isLt
  simpa only [mulVec,dotProduct,map_apply,LPFeasibility.matrix,of_apply,LPFeasibility.rhs,
    List.getElem_map,asRow,satisfies,evaluate] using h _ (List.getElem_mem hi)

theorem matrix_cast {m : ℕ} (C : List LinearInequality) (z : List ℚ)
    (h : (LPFeasibility.matrix C m).map (Int.cast : ℤ → ℚ) *ᵥ
      (fun j : Fin m => z.getD j.1 0) ≤ fun i => (LPFeasibility.rhs C i : ℚ)) :
    (LPFeasibility.matrix C m).map (Int.cast : ℤ → ℝ) *ᵥ
      (fun j : Fin m => (z.getD j.1 0 : ℝ)) ≤ fun i => (LPFeasibility.rhs C i : ℝ) := by
  intro i
  have hi := Rat.cast_le (K := ℝ) |>.mpr (h i)
  simpa only [mulVec,dotProduct,map_apply,Rat.cast_sum,Rat.cast_mul,Rat.cast_intCast] using hi

variable {n : ℕ} {x : Sym2 (Fin n) → ℝ} {D : Finset (Fin n)}
  {cost : List ℤ} {w : ℝ} {r : Fin n} {p : Pins n}

theorem solve_spec (hx : x ∈ subtourLP n) (hc : Represents x D cost w)
    (feas : ∃ y, legal r p y) :
    optimal r p cost (result n (solve (target n r.val cost (tags p)))) := by
  let rows := system n r.val (tags p)
  let C := rows.map asRow
  let F : Set (Fin (dim n) → ℝ) := {v |
    (LPFeasibility.matrix C (dim n)).map (Int.cast : ℤ → ℝ) *ᵥ v ≤
      fun i => (LPFeasibility.rhs C i : ℝ)}
  have hf : ∃ v, v ∈ F := feas.imp fun v h => (matrix_iff rows v).mpr h
  have hb : BddBelow ((fun v => evaluate v cost) '' F) := by
    refine ⟨0,?_⟩
    rintro _ ⟨v,hv,rfl⟩
    exact objective_lower (r:=r) (p:=p) hx hc ((matrix_iff rows v).mp hv)
  obtain ⟨z,hz,_,hlegal,hopt⟩ := lpMinimize_spec (dim n) C cost hf hb
  change optimal r p cost (result n ((lpMinimize (dim n) C cost).getD []))
  rw [hz]
  refine ⟨(matrix_iff rows _).mp (matrix_cast C z hlegal),?_⟩
  exact fun v hv => hopt v ((matrix_iff rows v).mpr hv)

theorem smallSides_length (n r : ℕ) (D : List ℕ) (xs : List ℚ) :
    (smallSides n r D xs).length = n^4 :=
  candidates_length D xs solve n r

theorem smallSides_covers (D : List ℕ) (xs : List ℚ)
    (hx : edgeVec n xs ∈ subtourLP n) (hr : r ∉ members n D)
    (hD : cutSum (edgeVec n xs) (members n D) ≤ 4) :
    ∀ I, Side (edgeVec n xs) (members n D) r I →
      ∃ L ∈ smallSides n r.val D xs, members n L = I :=
  candidates_covers D xs solve r hx hr hD fun _ hf =>
    solve_spec hx (coefficients_correct D xs) hf

end Reservations.Paper.SmallCut
#print axioms Reservations.Paper.SmallCut.solve_spec
#print axioms Reservations.Paper.SmallCut.smallSides_covers
