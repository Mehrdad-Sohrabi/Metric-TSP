import Reservations.Unchanged

/-! # Accounting for the unused part of each clear component -/
noncomputable section
namespace Reservations.Bands.Schedules
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Grid Column
set_option maxHeartbeats 1900000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
    (P : Schedules d hx) {T : Labels n} {t : ℝ}

def residualCell (x : Vec n) (U : Piece n) := Grid.excess x U - capped x U

def clearPrice (t : ℝ) := ∑ C ∈ P.clear t, Grid.excess x (compVerts C)

theorem excess_charge (hx : x ∈ subtourLP n) (r : Fin n) {U : Piece n} (hu : U.Nonempty) :
    Grid.excess x U ≤ cellCharge x r U := by
  by_cases h : U = univ
  · rw [h,Grid.excess,ite_eq_left rfl]
    exact cellCharge_nonneg hx r (h ▸ hu)
  rw [Grid.excess,ite_eq_right h,cellCharge]
  split <;> linarith

theorem cleared (hc : IsMetric c) (ht : 0 < t) (f : Piece n → ℝ)
    (hf : ∀ U : Piece n, U.Nonempty → 0 ≤ f U) :
    (∑ U ∈ unchanged d hc t, f U) ≤ ∑ C ∈ P.clear t, f (compVerts C) := by
  rw [← sum_image (comp_injective c t).injOn]
  exact sum_le_sum_of_subset_of_nonneg (fun _ h => P.persistent hc ht h)
    fun U h _ => by
      obtain ⟨C,_,rfl⟩ := mem_image.mp h
      exact hf _ (compVerts_nonempty C)

theorem cleared_plus (hc : IsMetric c) (ht : 0 < t) :
    (∑ U ∈ unchanged d hc t, residualCell x U) +
     (truncatedAt c x t - ∑ _i ∈ P.active t, 2*(hp:ℝ)) ≤ P.clearPrice t := by
  have h := P.cleared hc ht (residualCell x)
    (fun U _ => sub_nonneg.mpr (min_le_left _ _))
  simp only [residualCell,sum_sub_distrib] at h ⊢
  unfold clearPrice
  linarith only [h,P.clear_lower t]

theorem prices_and_endpoints (hT : Greedy P.priorityKey T) (ht : 0 < t)
    {u v : Fin P.m → (edgeGraph (T ∩ P.lowPrefix t)).ConnectedComponent}
    (h₁ : ∀ i ∈ P.active t, compVerts (u i) = P.U i)
    (h₂ : ∀ i ∈ P.active t, compVerts (v i) = P.V i)
    (r : Fin n) :
    let A := (P.active t).biUnion (fun i => ({u i,v i} : Finset _))
    let D := fun j : (edgeGraph (T ∩ P.lowPrefix t)).ConnectedComponent =>
      cellCharge x r (compVerts j)
    (∑ j ∈ A, D j) + (P.clearPrice t) ≤
      ∑ j, D j := by
  intro A D
  have dis : Disjoint A ((P.clear t).image (P.liftCell T t)) := by
    refine disjoint_left.mpr fun j hj hm => ?_
    obtain ⟨C,hc,rfl⟩ := mem_image.mp hm
    obtain ⟨i,hi,hj⟩ := mem_biUnion.mp hj
    have endpt : compVerts (P.liftCell T t C) ∈ (P.step i).ends := by
      rcases mem_insert.mp hj with eq|h
      · rw [eq,h₁ i hi]
        exact mem_insert_self _ _
      · rw [mem_singleton.mp h,h₂ i hi]
        exact mem_insert_of_mem (mem_singleton_self _)
    rw [P.lift_eq hT ht hc] at endpt
    obtain ⟨v,hv⟩ := compVerts_nonempty C
    exact disjoint_left.mp (P.clear_side hc hi endpt) hv hv
  have inj : Set.InjOn (P.liftCell T t) (↑(P.clear t)) := by
    intro C hc B hb eq
    obtain ⟨v,hv⟩ := compVerts_nonempty C
    have hh := (P.lift_eq hT ht hc).symm.trans
      ((congrArg compVerts eq).trans (P.lift_eq hT ht hb))
    exact (mem_compVerts.mp hv).symm.trans (mem_compVerts.mp (hh ▸ hv))
  have cap : P.clearPrice t ≤
      ∑ j ∈ (P.clear t).image (P.liftCell T t), D j := by
    rw [sum_image inj]
    refine sum_le_sum fun C h => ?_
    unfold D
    rw [P.lift_eq hT ht h]
    exact excess_charge hx r (compVerts_nonempty C)
  refine (add_le_add le_rfl cap).trans ?_
  rw [← sum_union dis]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ =>
    cellCharge_nonneg hx r (compVerts_nonempty i)
theorem cleared_all (hc : IsMetric c) (ht : 0 < t) :
    (∑ U ∈ unchanged d hc t, Grid.excess x U) ≤ P.clearPrice t := by
  refine P.cleared hc ht (Grid.excess x) ?_
  intro U h
  by_cases hu : U = univ
  · simp [hu,Grid.excess]
  rw [Grid.excess,ite_eq_right hu]
  exact sub_nonneg.mpr (hx.2.2 _ h hu)

end Reservations.Bands.Schedules
