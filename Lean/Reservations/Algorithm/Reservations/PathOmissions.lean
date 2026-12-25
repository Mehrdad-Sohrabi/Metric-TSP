import Reservations.PathSearchBill

/-!
# Exact loss at a witness
All original labels to targets are admitted together. Omitting the
predecessor, or another neighbor during an edit, costs its actual mass.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price SimpleGraph
open Paths.Search Paths.Polygon.Problem
set_option maxHeartbeats 1500000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {P : Paths.Polygon.Problem} {L : Layout P} (B : Line L n)

def targets (B : Line L n) (i : ℕ) := (L.targets i).image B.cell

def omitted (i : ℕ) := q.neighbors (B.cell i) \ targets B i

def netWeight (i : ℕ) :=
  1 - q.loss (B.cell i) - ∑ A ∈ q.omitted B i, pairSum x (B.cell i) A

theorem loss_exact (i : ℕ) (hi : B.cell i ∈ q.final)
    (h : targets B i ⊆ q.neighbors (B.cell i)) :
    forbidden B x i (L.targets i) = 1-q.netWeight B i := by
  have he : B.linksTo i (L.targets i) = betweenEdges (B.cell i) ((targets B i).biUnion id) := by
    ext e
    rw [B.at_target,betweenEdges,mem_filter,and_iff_right (mem_univ _)]
    constructor
    · rintro ⟨j,hj,u,hu,v,hv,rfl⟩
      exact ⟨u,hu,v,mem_biUnion.mpr ⟨B.cell j,mem_image_of_mem _ hj,hv⟩,rfl⟩
    · rintro ⟨u,hu,v,hv,rfl⟩
      obtain ⟨A,hA,hv⟩ := mem_biUnion.mp hv
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hA
      exact ⟨j,hj,u,hu,v,hv,rfl⟩
  have hs : targets B i ⊆ R.children := h.trans ((filter_subset _ _).trans q.final_sub)
  have hd : Disjoint (B.cell i) ((targets B i).biUnion id) := by
    refine disjoint_left.mpr (fun u hu hv => ?_)
    obtain ⟨A,hA,ha⟩ := mem_biUnion.mp hv
    exact disjoint_left.mp (R.children_disjoint (q.final_sub hi) (hs hA)
      (q.neighbors_mem (h hA)).2.ne) hu ha
  have hb : betweenEdges (B.cell i) ((targets B i).biUnion id) ⊆ cutEdges (B.cell i) := by
    intro e he
    obtain ⟨u,hu,v,hv,rfl⟩ := (mem_filter.mp he).2
    exact mem_cutEdges_pair.mpr (.inl ⟨hu,fun h => disjoint_left.mp hd h hv⟩)
  rw [forbidden,he,sum_sdiff_eq_sub hb,sum_betweenEdges x hd,← R.union_mass _ hs,
    netWeight,omitted,sum_sdiff_eq_sub h]
  unfold loss neighbors cutSum
  ring

theorem netWeight_le (hx : x ∈ subtourLP n) {i : ℕ} {V : Piece n}
    (hv : V ∈ q.omitted B i)
    (h : 1-Incidence.paperPolicy.f-q.loss (B.cell i)-surcharge x V < pairSum x (B.cell i) V) :
    q.netWeight B i < fh := by
  have hh := single_le_sum (f := pairSum x (B.cell i)) (fun _ _ => pairSum_nonneg hx.1 _ _) hv
  have ht : Incidence.paperPolicy.f+surcharge x V ≤ fh := by
    rw [surcharge,← add_sub_assoc,add_sub_cancel_left]
    have hk : Incidence.paperPolicy.fH = fh := rfl
    rw [← hk]
    unfold Incidence.Policy.threshold
    split
    · exact Incidence.paperPolicy.ordered.trans Incidence.paperPolicy.ordered'
    split
    · exact Incidence.paperPolicy.ordered'
    exact le_rfl
  rw [netWeight]
  linarith only [h,hh,ht]

end Reservations.Bands.Region.Schedule
