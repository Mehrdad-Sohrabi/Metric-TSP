import Reservations.LowComponent

/-! # Capped excess on untouched components at a fixed threshold -/
noncomputable section
namespace Reservations.Bands.Schedules
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price
set_option maxHeartbeats 2100000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
    (P : Schedules d hx) {T : Labels n} {t : ℝ}

theorem cap_total (x : Vec n) (c : Vec n) (t : ℝ) :
    Grid.truncatedAt c x t =
      ∑ C : (edgeGraph (low c t)).ConnectedComponent, Grid.capped x (compVerts C) := by
  refine sum_congr rfl fun C _ => ?_
  by_cases h : compVerts C = univ
  · simp [h,Grid.cap_full]
  · simp [h,Grid.capped,Grid.excess]

theorem capped_bound (hx : x ∈ subtourLP n) (r : Fin n) {U : Piece n} (hu : U.Nonempty) :
    Grid.capped x U ≤ cellCharge x r U := by
  by_cases h : U = univ
  · rw [h,Grid.cap_full]
    exact cellCharge_nonneg hx r (h ▸ hu)
  unfold Grid.capped Grid.excess
  rw [ite_eq_right h]
  apply (min_le_left _ _).trans
  unfold cellCharge
  split <;> linarith

theorem clear_lower (t : ℝ) :
    Grid.truncatedAt c x t - ∑ _i ∈ P.active t, 2*(Column.hp:ℝ) ≤
      ∑ C ∈ P.clear t, Grid.capped x (compVerts C) := by
  have nn : (0:ℝ) ≤ Column.hp := by exact_mod_cast Column.domainChecks.1.le
  have h := P.touched_bound t
  have he : ((P.excluded t).card:ℝ) ≤ ((P.active t).card:ℝ)*2 := by exact_mod_cast h
  have b : (∑ C ∈ P.excluded t, Grid.capped x (compVerts C)) ≤
      ∑ _i ∈ P.active t, 2*(Column.hp:ℝ) := by
    apply (sum_le_sum fun C _ => min_le_right (Grid.excess x (compVerts C)) (Column.hp:ℝ)).trans
    rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right he nn
  rw [clear,sum_sdiff_eq_sub (subset_univ _),cap_total]
  exact sub_le_sub le_rfl b

theorem clear_and_endpoints (hT : Greedy P.priorityKey T) (ht : 0 < t)
    {u v : Fin P.m → (edgeGraph (T ∩ P.lowPrefix t)).ConnectedComponent}
    (h₁ : ∀ i ∈ P.active t, compVerts (u i) = P.U i)
    (h₂ : ∀ i ∈ P.active t, compVerts (v i) = P.V i)
    (r : Fin n) :
    let A := (P.active t).biUnion (fun i => ({u i,v i} : Finset _))
    let D := fun j : (edgeGraph (T ∩ P.lowPrefix t)).ConnectedComponent =>
      cellCharge x r (compVerts j)
    (∑ j ∈ A, D j) + (Grid.truncatedAt c x t - ∑ _i ∈ P.active t, 2*(Column.hp:ℝ)) ≤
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
  have cap : Grid.truncatedAt c x t - ∑ _i ∈ P.active t, 2*(Column.hp:ℝ) ≤
      ∑ j ∈ (P.clear t).image (P.liftCell T t), D j := by
    rw [sum_image inj]
    refine (P.clear_lower t).trans (sum_le_sum fun C h => ?_)
    unfold D
    rw [P.lift_eq hT ht h]
    exact capped_bound hx r (compVerts_nonempty C)
  refine (add_le_add le_rfl cap).trans ?_
  rw [← sum_union dis]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ =>
    cellCharge_nonneg hx r (compVerts_nonempty i)
