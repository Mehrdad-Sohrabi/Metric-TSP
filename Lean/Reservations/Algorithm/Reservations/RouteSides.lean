import Reservations.PathFinalKit

/-! # Counting the side components at a deletion -/
noncomputable section
namespace Reservations.Bands.Region.Step
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual Route Schedule
open RecursiveTSP.Pricing
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d} {s : Step n}
  {U V W A : Piece n} {D : Finset (Piece n)} {w : Vec n} {G : Edges n}

def sides (s : Step n) (R : Region d) :=
  ((clusters R.graph s.rest).erase s.C).filter fun D =>
    ∃ U ∈ s.ends, ∃ V ∈ D, R.graph.Adj U V

theorem side_iff : D ∈ s.sides R ↔ D ≠ s.C ∧ D ∈ clusters R.graph s.rest ∧
    ∃ U ∈ s.ends, ∃ V ∈ D, R.graph.Adj U V := by
  rw [sides,mem_filter,mem_erase,and_assoc]

theorem cluster_at (h : D ∈ clusters R.graph s.rest) (hu : U ∈ D) :
    D = cluster R.graph s.rest U := by
  obtain ⟨V,_,rfl⟩ := mem_image.mp h
  exact cluster_eq hu

theorem in_rest (h : D ∈ clusters R.graph s.rest) : D ⊆ s.rest := by
  obtain ⟨V,_,rfl⟩ := mem_image.mp h
  exact fun _ hh => (mem_cluster.mp hh).1

theorem uniform_cluster (h : D ∈ clusters R.graph s.rest)
    (hf : Agrees R A s.rest) (hu : U ∈ D) (hv : V ∈ D) : See A U = See A V := by
  rw [cluster_at h hu] at hv
  exact hf.reach (mem_cluster.mp hv).2

namespace Available
variable (a : s.Available R)
include a

theorem principal : s.C ∈ clusters R.graph s.rest := by
  obtain ⟨v,hv,eq⟩ := a.comp
  exact mem_image.mpr ⟨v,hv,eq.symm⟩

theorem contact (h : U ∈ s.ends) : ∃ V ∈ s.C, R.graph.Adj U V := by
  rcases mem_insert.mp h with h|h
  · exact h.symm ▸ a.touchU
  exact (mem_singleton.mp h).symm ▸ a.touchV

theorem origin_eq (h : D ∈ clusters R.graph s.rest) (hU : U ∈ s.ends)
    (hV : V ∈ D) (he : R.graph.Adj U V) :
    previous R s D = cluster R.graph s.live U := by
  have hv := in_rest h hV
  have adj : (Exposure.remaining R.graph s.live).Adj U V :=
    ⟨he,ends_sub a hU,s.rest_sub hv⟩
  rw [cluster_at h hV,previous_eq hv]
  exact (cluster_eq (mem_cluster.mpr ⟨s.rest_sub hv,adj.reachable⟩)).symm

theorem same_origin (h : D ∈ s.sides R) : previous R s D = previous R s s.C := by
  obtain ⟨_,hh,U,hu,V,hv,he⟩ := side_iff.mp h
  obtain ⟨W,hw,he'⟩ := a.contact hu
  exact (a.origin_eq hh hu hv he).trans (a.origin_eq a.principal hu hw he').symm

theorem side_count : (s.sides R).card ≤ s.increase R := by
  let P := clusters R.graph s.rest
  have hs : s.sides R ⊆ P := fun _ h => (side_iff.mp h).2.1
  have sub : clusters R.graph s.live ⊆ (P \ s.sides R).image (previous R s) := by
    intro L hl
    rw [← a.previous_image] at hl
    obtain ⟨D,hd,rfl⟩ := mem_image.mp hl
    by_cases h : D ∈ s.sides R
    · exact mem_image.mpr ⟨s.C,mem_sdiff.mpr ⟨a.principal,fun h => (side_iff.mp h).1 rfl⟩,
        (a.same_origin h).symm⟩
    exact mem_image.mpr ⟨D,mem_sdiff.mpr ⟨hd,h⟩,rfl⟩
  have lt := (card_le_card sub).trans card_image_le
  rw [card_sdiff_of_subset hs,show P = clusters R.graph s.rest from rfl,a.count] at lt
  have h' := card_le_card hs
  rw [show P = clusters R.graph s.rest from rfl,a.count] at h'
  omega

end Available

end Reservations.Bands.Region.Step
