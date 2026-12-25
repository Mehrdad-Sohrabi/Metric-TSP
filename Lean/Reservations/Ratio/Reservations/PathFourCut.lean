import Reservations.PathInactiveTable
import Reservations.PathSimpleBlocks
import Reservations.PathShoreBudget

/-!
# Section 6.5, the four-terminal cut

In a four-child block each mark has precisely the other three children
as neighbors. When all excesses are below the first threshold the block
is proper. Its subtour cut then rules out four marks and bounds the
excess at the remaining vertex of a three-mark block.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global
set_option maxHeartbeats 3900000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  (q : Schedule R R.children) {J : Finset (Piece n)} {U V : Piece n}

theorem at_mark_small (hu : U ∈ q.marked J) :
    cutSum x U-2 ≤ Incidence.paperPolicy.y :=
  (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hu).2.1).1).2.2.2.2.1

theorem four_usable (ht : J.card = 4) (hu : U ∈ q.marked J) :
    usable R.graph J U = J.erase U := by
  apply eq_of_subset_of_card_le
  · intro V hv
    obtain ⟨h,ha,_⟩ := mem_usable.mp hv
    exact mem_erase.mpr ⟨ha.ne.symm,h⟩
  rw [card_erase_of_mem (mem_filter.mp hu).1,ht,(mem_filter.mp hu).2.2.2.1]

theorem four_neighbors (hj : J ∈ q.cyclic) (ht : J.card = 4) (hu : U ∈ q.marked J) :
    q.neighbors U = J.erase U := by
  refine Subset.antisymm (fun V hv => mem_erase.mpr ⟨(q.neighbors_mem hv).2.ne.symm,
    q.only_neighbors hj (mem_filter.mp hu).1 (mem_filter.mp hu).2.1 hv⟩) ?_
  rw [← q.four_usable ht hu]
  exact q.usable_neighbors (q.blocks.sub _ (mem_filter.mp hj).1) _

theorem four_proper (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (ht : J.card = 4) (hu : U ∈ q.marked J)
    (small : ∀ V ∈ J, cutSum x V - 2 ≤ Incidence.paperPolicy.aH) :
    J.biUnion id ≠ univ := by
  intro he
  have hm := (mem_filter.mp hu).1
  have hsub := q.blocks.sub _ (mem_filter.mp hj).1
  have hc : (J.erase U).biUnion id = Uᶜ := by
    ext i
    rw [mem_biUnion,mem_compl]
    constructor
    · rintro ⟨W,hw,hi⟩
      obtain ⟨hn,hW⟩ := mem_erase.mp hw
      exact disjoint_left.mp (R.children_disjoint (q.final_sub (hsub hW))
        (q.final_sub (hsub hm)) hn) hi
    intro hi
    obtain ⟨W,hw,h⟩ := mem_biUnion.mp (show i ∈ J.biUnion id from he.symm ▸ mem_univ _)
    exact ⟨W,mem_erase.mpr ⟨fun hh => hi (hh ▸ h),hw⟩,h⟩
  have h₁ : q.loss U = 0 := by
    change cutSum x U - ∑ V ∈ q.neighbors U, pairSum x U V = 0
    rw [q.four_neighbors hj ht hu,R.union_mass U ((erase_subset _ _).trans
      (hsub.trans q.final_sub)),hc,cutSum_eq_pairSum,sub_self]
  have h₂ : (∑ V ∈ usable R.graph J U, surcharge x V) = 0 := by
    refine sum_eq_zero fun V hv => ?_
    rw [surcharge,Incidence.Policy.threshold,ite_eq_left (small V (mem_usable.mp hv).1),sub_self]
  have hh := q.mark_delta hx hq hj hu
  rw [delta,h₁,h₂] at hh
  have he' := q.at_mark_small hu
  have h₃ : Incidence.paperPolicy.y ≤ 1-3*Incidence.paperPolicy.f := by
    norm_num [Incidence.paperPolicy,Column.y,Column.f]
  linarith only [hh,he',h₃]

theorem four_cut (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (ht : J.card = 4) (hm : (q.marked J).Nonempty)
    (small : ∀ V ∈ J, cutSum x V - 2 ≤ Incidence.paperPolicy.aH) :
    2 ≤ q.edgeExposure J := by
  obtain ⟨U,hu⟩ := hm
  have hs := q.blocks.sub _ (mem_filter.mp hj).1
  obtain ⟨i,hi⟩ := (R.mem_children.mp (q.final_sub (hs (mem_filter.mp hu).1))).1.nonempty
  exact (hx.2.2 _ ⟨i,mem_biUnion.mpr ⟨U,(mem_filter.mp hu).1,hi⟩⟩
    (q.four_proper hx hq hj ht hu small)).trans (q.exposure_lower hx hs)

theorem mark_exposure (hj : J ∈ q.cyclic) (hu : U ∈ q.marked J) :
    q.exposureAt J U = q.loss U := by
  have hs := q.blocks.sub _ (mem_filter.mp hj).1
  have he : (∑ V ∈ J, q.bond q.F U V) = q.reception q.F U := by
    refine sum_subset hs fun V hv hn => ?_
    exact ite_eq_right fun h => hn (q.only_neighbors hj (mem_filter.mp hu).1
      (mem_filter.mp hu).2.1 (mem_filter.mpr ⟨hv,q.indexed_le Subset.rfl h⟩))
  rw [exposureAt,he,(q.reception_full U).resolve_right
    (not_not.mpr (hs (mem_filter.mp hu).1)),sub_sub_cancel]

theorem four_marks_impossible (hx : x ∈ subtourLP n) (hq : q.Full)
    (hj : J ∈ q.cyclic) (ht : J.card = 4) : (q.marked J).card ≤ 3 := by
  by_contra! hn
  have he := eq_of_subset_of_card_le (show q.marked J ⊆ J from filter_subset _ _)
    (by omega)
  have h := q.four_cut hx hq hj ht (card_pos.mp (by omega))
    (fun V hv => (q.at_mark_small (he.symm ▸ hv)).trans Incidence.paperPolicy.small)
  have h₁ : q.edgeExposure J ≤ ∑ _V ∈ J, Incidence.paperPolicy.θ :=
    sum_le_sum fun V hv => (q.mark_exposure hj (he.symm ▸ hv)).le.trans
      (mem_filter.mp (show V ∈ q.marked J from he.symm ▸ hv)).2.2.1
  rw [sum_const,ht,nsmul_eq_mul] at h₁
  have h₂ : (4:ℝ)*Incidence.paperPolicy.θ < 2 := by norm_num [Incidence.paperPolicy,Column.theta]
  exact h₂.not_ge (h.trans h₁)

end Reservations.Bands.Region.Schedule
