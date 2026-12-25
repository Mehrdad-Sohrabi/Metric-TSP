import Reservations.LiftFlow

/-! # Physical directed contributions on the expanded rows -/
noncomputable section
namespace Reservations.Purchase.Offer
open Finset TSPGap Cover Hierarchy Multi Wall Matrix Twins
open scoped Classical
set_option maxHeartbeats 1600000
variable {n : ℕ} {I P C : Type} [PartialOrder P] {V : P → Type}
  {F : Offer n I P C} (H : Cells (Cities n) V)
  [∀ p, DecidableEq (V p)] [Fintype C]
  {k : Scope (Dir I) P} {f : Flow n}

theorem book_local (ok : F.accepts k f) {q : P} (X : Test (V q)) :
    (fun j => Test.coeff (F.arcs H q j) X) ⬝ᵥ F.book k f =
      if k.counts F.parent q then ∑ h ∈ H.expand X.inside, ∑ t ∈ (H.expand X.outside)ᶜ, f h t
      else 0 := by
  have eq (j : C) (h : F.scope j = k) :
      Test.coeff (F.arcs H q j) X =
      if k.counts F.parent q then
        (if (F.edge j).1 ∈ H.expand X.inside ∧ (F.edge j).2 ∉ H.expand X.outside then 1 else 0)
      else 0 := by
    simp only [arcs,Cells.arcs,h]
    split
    · rw [H.local_coeff]
      rfl
    rfl
  rw [book_price ok _ (fun h t => if k.counts F.parent q then
    (if h ∈ H.expand X.inside ∧ t ∉ H.expand X.outside then 1 else 0) else 0) eq]
  by_cases use : k.counts F.parent q
  · simp only [ite_eq_left use,ite_mul,one_mul,zero_mul]
    have r (A : Finset (Cities n)) (φ : Cities n → ℝ) :
        (∑ u ∈ A, φ u) = ∑ u, if u ∈ A then φ u else 0 := by
      rw [← sum_filter,filter_mem_eq_inter,univ_inter]
    rw [r (H.expand X.inside)]
    apply sum_congr rfl
    intro u _
    rw [r (H.expand X.outside)ᶜ]
    by_cases hu : u ∈ H.expand X.inside <;> simp [hu]
  simp [use]

end Reservations.Purchase.Offer
