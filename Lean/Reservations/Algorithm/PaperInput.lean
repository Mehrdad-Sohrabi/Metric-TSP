import MatrixStatement

/-!
# The two rational matrices in Theorem 1.1

Costs use row-major order, and the symmetric subtour point uses one
rational entry per unordered pair in lexicographic order. This is the
actual input of the deterministic shift and the pair constructions.
-/
namespace Reservations.Paper
open Finset MetricTSP
set_option maxHeartbeats 1800000
variable {n : ℕ}

def entries (x : Fin n → Fin n → ℚ) (e : ℕ × ℕ) : ℚ :=
  if h : e.1 < n then if k : e.2 < n then x ⟨e.1,h⟩ ⟨e.2,k⟩ else 0 else 0

def lpEntries (x : Fin n → Fin n → ℚ) : List ℚ :=
  (edgePairs n).map (entries x)

def matrixInput (c x : Fin n → Fin n → ℚ) : MatrixInput × List ℚ :=
  ((n,(List.finRange n).flatMap fun i => (List.finRange n).map (c i)),lpEntries x)

theorem entries_length (x : Fin n → Fin n → ℚ) :
    (lpEntries x).length = (edgePairs n).length := List.length_map _

theorem entries_pair (x : Fin n → Fin n → ℚ) (xs : ∀ i j, x i j = x j i)
    (xd : ∀ i, x i i = 0) (u v : Fin n) :
    edgeVec n (lpEntries x) s(u,v) = (x u v : ℝ) := by
  rcases lt_trichotomy u.val v.val with h|h|h
  · rw [lpEntries,edgeVec_map_of_lt _ _ h]
    simp [entries,u.isLt,v.isLt]
  · obtain rfl := Fin.ext h
    rw [xd,edgeVec_of_isDiag _ _ (Sym2.mk_isDiag_iff.mpr rfl),Rat.cast_zero]
  · rw [Sym2.eq_swap,lpEntries,edgeVec_map_of_lt _ _ h,xs u v]
    simp [entries,u.isLt,v.isLt]

theorem feasible_entries (x : Fin n → Fin n → ℚ) (xs : ∀ i j, x i j = x j i)
    (xn : ∀ i j, 0 ≤ x i j) (xd : ∀ i, x i i = 0)
    (deg : ∀ i, ∑ j, x i j = 2)
    (cuts : ∀ S : Finset (Fin n), S.Nonempty → S ≠ univ → 2 ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, x i j) :
    IsHeldKarpFeasible (edgeVec n (lpEntries x)) := by
  let X := fun i j => (x i j : ℝ)
  have hxs : ∀ i j, X i j = X j i := fun i j => congrArg (fun t : ℚ => (t:ℝ)) (xs i j)
  have hxn : ∀ i j, 0 ≤ X i j := fun i j => Rat.cast_nonneg.mpr (xn i j)
  have hxd : ∀ i, X i i = 0 := fun i => by simp only [X,xd,Rat.cast_zero]
  have hdeg : ∀ i, ∑ j, X i j = 2 := by
    intro i
    dsimp only [X]
    exact_mod_cast deg i
  have hcuts : ∀ S : Finset (Fin n), S.Nonempty → S ≠ univ → 2 ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, X i j := by
    intro S hs hu
    dsimp only [X]
    exact_mod_cast cuts S hs hu
  have hy := Poly.feasible (Poly.matrix_lp X hxs hxn hxd hdeg hcuts)
  have eq : edgeVec n (lpEntries x) = Poly.offDiagonal (Sym2.lift ⟨X,hxs⟩) := by
    ext e
    by_cases he : e.IsDiag
    · rw [edgeVec_of_isDiag _ _ he,Poly.offDiagonal,ite_eq_left he]
    rw [Poly.offDiagonal,ite_eq_right he]
    induction e using Sym2.ind with
    | _ i j => exact entries_pair x xs xd i j
  rw [eq]
  exact hy
end Reservations.Paper
