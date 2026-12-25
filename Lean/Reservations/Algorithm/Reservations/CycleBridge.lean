import Reservations.Density
import TSPGap.Tour
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# From a cyclic permutation to a Hamiltonian walk

The polynomial-time statement charges each consecutive pair of a permutation
and its closing edge. The integrality ratio uses Hamiltonian walks. The two
representations give exactly the same cost for the output permutation.
-/

noncomputable section
namespace Reservations.Public
open TSPGap Finset

variable {n : ℕ}

private theorem line_sum (c : Vec n) {k : ℕ} (f : Fin (k+1) → Fin n) :
    listCost c (List.ofFn f) = ∑ i : Fin k, c s(f i.castSucc, f i.succ) := by
  induction k with
  | zero => simp [List.ofFn_succ]
  | succ k ih =>
    rw [List.ofFn_succ, Fin.sum_univ_succ]
    have h := ih (fun i => f i.succ)
    rw [List.ofFn_succ] at h ⊢
    rw [listCost_cons_cons, h]
    rfl

theorem cyclic_walk (hn : 3 ≤ n) (c : Vec n) (σ : Equiv.Perm (Fin n)) :
    ∃ (v : Fin n) (w : (⊤ : SimpleGraph (Fin n)).Walk v v),
      w.IsHamiltonianCycle ∧ tourCost c w = ∑ i : Fin n, c s(σ i,σ (finRotate n i)) := by
  cases n with
  | zero => omega
  | succ k =>
    let ρ := (finRotate (k+1)).trans σ
    let f : Fin (k+1+1) → Fin (k+1) := Fin.cons (σ 0) (fun i => ρ i)
    have nd : (List.ofFn (fun i => ρ i)).Nodup := List.nodup_ofFn.mpr ρ.injective
    have all : ∀ v, v ∈ List.ofFn (fun i => ρ i) :=
      fun v => List.mem_ofFn.mpr (ρ.surjective v)
    have last : (List.ofFn (fun i => ρ i)).getLastD (σ 0) = σ 0 := by
      rw [List.ofFn_succ', List.concat_eq_append, List.getLastD_concat]
      change σ (finRotate (k+1) (Fin.last k)) = σ 0
      rw [finRotate_last]
    obtain ⟨w,hw,cost⟩ := exists_hamiltonianCycle_of_nodup (c := c) hn nd all last
    have head : List.ofFn f = σ 0 :: List.ofFn (fun i => ρ i) := by
      rw [List.ofFn_succ]; simp [f]
    refine ⟨σ 0, w, hw, ?_⟩
    rw [cost, ← head, line_sum]
    apply sum_congr rfl
    intro i _
    have left : f i.castSucc = σ i := by
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · rw [Fin.castSucc_succ]
        simp only [f, Fin.cons_succ]
        change σ (finRotate (k+1) j.castSucc) = σ j.succ
        exact congrArg σ (finRotate_of_lt j.isLt)
    rw [left]
    simp [f,ρ]

/-- A proof of the cyclic sum bound suffices with no appeal to an optimal tour. -/
theorem tour_of_cyclic (hn : 3 ≤ n) {c : Vec n} {b : ℝ}
    (σ : Equiv.Perm (Fin n)) (h : ∑ i : Fin n, c s(σ i,σ (finRotate n i)) ≤ b) :
    TourAt c b := by
  obtain ⟨v,w,hw,e⟩ := cyclic_walk hn c σ
  exact ⟨v,w,hw,e.trans_le h⟩

end Reservations.Public
