import Reservations.PathParallelBypass

/-!
# Section 6.7, the interior cuts of three or more parallel strings

No adjacency at an ordinary interior can run to a different string.
The subtour constraint on the entire interior therefore gives two
units from missing incidence and mass at the two terminals.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Exposure
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  (q : Schedule R R.children) {J A : Finset (Piece n)}
  {U V W X Z : Piece n}

theorem parallel_confined (hj : q.relevant J) (ht : (q.terminals J).card = 2)
    (hm : 3 ≤ (q.strings J).card) (ha : A ∈ q.strings J) (hu : U ∈ A)
    (hx : X ∈ q.neighbors U) : X ∈ A ∪ q.terminals J := by
  have hb := (mem_filter.mp hj.1).1
  have hc := (mem_filter.mp hj.1).2
  obtain ⟨hu',ho⟩ := mem_inter.mp (component_sub ha hu)
  have hx' := q.witness_neighbors hb hu' ho hx
  by_contra hn
  have hw (Y) (hy : Y ∈ usable R.graph J U) : Y ∈ A ∪ q.terminals J := by
    obtain ⟨hy,hadj⟩ := mem_usable.mp hy
    by_cases hy' : Y ∈ q.ordinary
    · exact mem_union_left _ (component_adj ha hu (mem_inter.mpr ⟨hy,hy'⟩) hadj)
    exact mem_union_right _ (mem_sdiff.mpr ⟨hy,hy'⟩)
  obtain ⟨V,hv⟩ := q.terminal_present hj
  have avoid (Y) (hy : Y ∈ A ∪ q.terminals J) (h : Y ∈ J.erase U) :
      Y ∈ (J.erase U).erase X := mem_erase.mpr ⟨fun eq => hn (eq ▸ hy),h⟩
  have terminal (Y) (hy : Y ∈ q.terminals J) : Y ∈ (J.erase U).erase X :=
    avoid Y (mem_union_right _ hy) (mem_erase.mpr
      ⟨fun eq => (mem_sdiff.mp hy).2 (eq.symm ▸ ho),(mem_sdiff.mp hy).1⟩)
  let M := remaining R.graph ((J.erase U).erase X)
  have conn (Y) (hy : Y ∈ usable R.graph J U) : M.Reachable V Y := by
    have hy' := mem_usable.mp hy
    have hr := hc.core_biconnected.erase U hu' V (mem_erase.mp (terminal _ hv)).2
      Y (mem_erase.mpr ⟨hy'.2.1.ne.symm,hy'.1⟩)
    refine propagate_reachable hr (fun Z => Z ∈ A ∪ q.terminals J → M.Reachable V Z)
      (fun _ => .refl _) ?_ (hw _ hy)
    intro P Q ih he hQ
    rcases mem_union.mp hQ with hqa|hqt
    · have hP : P ∈ A ∪ q.terminals J := by
        have hp := (mem_erase.mp he.2.1).2
        by_cases hop : P ∈ q.ordinary
        · exact mem_union_left _ (component_adj ha hqa (mem_inter.mpr ⟨hp,hop⟩) he.1.symm)
        exact mem_union_right _ (mem_sdiff.mpr ⟨hp,hop⟩)
      exact (ih hP).trans (Adj.reachable (show M.Adj P Q from
        ⟨he.1.1,avoid _ hP he.2.1,avoid _ hQ he.2.2⟩))
    exact q.parallel_reach hj.1 ht hm hv hqt (terminal _ hv) (terminal _ hqt)
  obtain ⟨Y,Z,_,he⟩ := card_eq_two.mp (q.ordinary_degree hb hu' ho)
  apply chord_separates hc hu' he hx' (q.neighbors_mem hx).2 (fun h => hn (hw X h))
  exact (conn Y (by rw [he];simp)).symm.trans (conn Z (by rw [he];simp))

theorem parallel_exposure (hj : q.relevant J) (ht : (q.terminals J).card = 2)
    (hm : 3 ≤ (q.strings J).card) (ha : A ∈ q.strings J) (hu : U ∈ A) :
    q.exposureAt A U = q.loss U + ∑ V ∈ q.terminals J, q.bond q.F U V := by
  have hb := q.blocks.sub _ (mem_filter.mp hj.1).1
  have hs := (component_sub ha).trans (show J ∩ q.ordinary ⊆ J from inter_subset_left)
  have hd : Disjoint A (q.terminals J) := disjoint_left.mpr fun _ h h' =>
    (mem_sdiff.mp h').2 (mem_inter.mp (component_sub ha h)).2
  have he : (∑ V ∈ A ∪ q.terminals J, q.bond q.F U V) = q.reception q.F U := by
    refine sum_subset (union_subset (hs.trans hb) (sdiff_subset.trans hb)) fun V hv hn => ?_
    exact ite_eq_right fun h => hn (q.parallel_confined hj ht hm ha hu
      (mem_filter.mpr ⟨hv,q.indexed_le Subset.rfl h⟩))
  rw [sum_union hd,(q.reception_full U).resolve_right (not_not.mpr (hb (hs hu)))] at he
  unfold exposureAt
  linarith only [he]

theorem parallel_cut (hx : x ∈ subtourLP n)
    (hj : q.relevant J) (ht : (q.terminals J).card = 2)
    (hm : 3 ≤ (q.strings J).card) (ha : A ∈ q.strings J) :
    2 ≤ (∑ U ∈ A, q.loss U) + ∑ V ∈ q.terminals J, ∑ U ∈ A, q.bond q.F V U := by
  have hb := q.blocks.sub _ (mem_filter.mp hj.1).1
  have hs := (component_sub ha).trans (show J ∩ q.ordinary ⊆ J from inter_subset_left)
  obtain ⟨V,hv⟩ := q.terminal_present hj
  have h := q.exposure_two hx (hs.trans hb) (component_nonempty ha) (fun hn =>
    (mem_sdiff.mp hv).2 (mem_inter.mp (component_sub ha (hn (hb (mem_sdiff.mp hv).1)))).2)
  rw [edgeExposure,sum_congr rfl (fun _ hu => q.parallel_exposure hj ht hm ha hu),
    sum_add_distrib,sum_comm (s := A) (t := q.terminals J)] at h
  exact h.trans_eq (congrArg (_ + ·)
    (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => q.bond_rev q.F _ _))

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.parallel_cut
