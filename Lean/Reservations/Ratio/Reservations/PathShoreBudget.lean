import Reservations.PathMembership

/-! # LP cut bounds on all subfamilies of surviving children -/

noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph Paths.Graphic
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H : Labels q.final.card} {J : Finset (Piece n)}
  {U V S W K : Piece n}

open Exposure
variable {A B C D : Finset (Piece n)} {s t : Step n}

def exposureAt (A : Finset (Piece n)) (U : Piece n) :=
  cutSum x U - ∑ V ∈ A, q.bond q.F U V

def edgeExposure (A : Finset (Piece n)) := ∑ U ∈ A, q.exposureAt A U

theorem bond_self (H : Labels q.final.card) (U) : q.bond H U U = 0 :=
  ite_eq_right (fun h => h.ne rfl)

theorem bond_rev (H : Labels q.final.card) (U V) : q.bond H U V = q.bond H V U := by
  rw [bond,bond,pairSum_comm,adj_comm]

theorem bond_le (hx : x ∈ subtourLP n) (H U V) :
    q.bond H U V ≤ pairSum x U V :=
  by unfold bond; split; exact le_rfl; exact pairSum_nonneg hx.1 _ _

theorem bond_ins (hn : U ∉ A) :
    q.edgeExposure (insert U A) =
      cutSum x U + q.edgeExposure A - 2*∑ V ∈ A, q.bond q.F U V := by
  have he : ∀ V ∈ A, q.exposureAt (insert U A) V = q.exposureAt A V - q.bond q.F U V := by
    intro V _
    rw [exposureAt,exposureAt,sum_insert hn,q.bond_rev q.F V U]
    ring
  rw [edgeExposure,sum_insert hn,sum_congr rfl he,sum_sub_distrib,exposureAt,
    sum_insert hn,q.bond_self,edgeExposure]
  ring

theorem exposure_lower (hx : x ∈ subtourLP n) (ha : A ⊆ q.final) :
    cutSum x (A.biUnion id) ≤ q.edgeExposure A := by
  induction A using Finset.induction_on with
  | empty => simp [edgeExposure,cutSum,cutEdges]
  | @insert U A hn ih =>
    obtain ⟨hu,ha⟩ := insert_subset_iff.mp ha
    have hd : Disjoint U (A.biUnion id) := by
      rw [disjoint_biUnion_right]
      exact fun _ hv => R.children_disjoint (q.final_sub hu) (q.final_sub (ha hv))
        (fun he => hn (he.symm ▸ hv))
    have hh := sum_le_sum (s := A) fun V _ => q.bond_le hx q.F U V
    rw [R.union_mass U (ha.trans q.final_sub)] at hh
    rw [q.bond_ins hn,biUnion_insert,id]
    linarith only [cutSum_add_cutSum_of_disjoint x hd,ih ha,hh]

theorem exposure_two (hx : x ∈ subtourLP n) (ha : A ⊆ q.final)
    (hn : A.Nonempty) (ho : ¬ q.final ⊆ A) : 2 ≤ q.edgeExposure A := by
  obtain ⟨U,hu⟩ := hn
  obtain ⟨i,hi⟩ := (R.mem_children.mp (q.final_sub (ha hu))).1.nonempty
  refine (hx.2.2 _ ⟨i,mem_biUnion.mpr ⟨U,hu,hi⟩⟩ ?_).trans (q.exposure_lower hx ha)
  intro he
  apply ho
  intro V hv
  obtain ⟨j,hj⟩ := (R.mem_children.mp (q.final_sub hv)).1.nonempty
  obtain ⟨W,hw,h⟩ := mem_biUnion.mp (show j ∈ A.biUnion id by rw [he]; exact mem_univ _)
  have hh : V = W := by_contra fun hne =>
    disjoint_left.mp (R.children_disjoint (q.final_sub hv) (q.final_sub (ha hw)) hne) hj h
  exact hh.symm ▸ hw

theorem exposure_private (hj : J ∈ q.blocks.blocks) (hu : U ∈ J \ q.joints) :
    q.exposureAt J U = q.loss U := by
  have h := q.blocks.sub _ hj (mem_sdiff.mp hu).1
  have he : (∑ V ∈ J, q.bond q.F U V) = q.reception q.F U := by
    refine sum_subset (q.blocks.sub _ hj) fun V hv hn => ?_
    exact ite_eq_right fun ha => hn (q.private_neighbors hj hu
      (mem_filter.mpr ⟨hv,q.indexed_le Subset.rfl ha⟩))
  rw [exposureAt,he,(q.reception_full U).resolve_right (not_not.mpr h),sub_sub_cancel]

theorem absent_two (hx : x ∈ subtourLP n) (hu : U ∈ q.final) (hz : q.frequency U = 0) :
    2 ≤ q.loss U := by
  have h := R.child_excess hx (q.final_sub hu)
  have he : q.final.filter (R.graph.Adj U) = ∅ := q.neighbors_absent hz hu
  rw [loss,he,sum_empty,sub_zero]
  exact sub_nonneg.mp h

end Reservations.Bands.Region.Schedule
