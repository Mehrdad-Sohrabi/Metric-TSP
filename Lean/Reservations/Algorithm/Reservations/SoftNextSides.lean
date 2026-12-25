import Reservations.SoftNextHubPaid
import Reservations.PathTwoOwners

/-! # A universal isolated terminal with a chord forces two unmarked terminals -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 5200000
set_option maxRecDepth 9000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J K M : Finset (Piece n)}
  {H T : Labels q.final.card} {B : q.BlockTrees} {S : q.PriceSeed}
  {p r u v w a b : Piece n}
variable {X : Piece n}

theorem missing_marks_of_chord (hj : J ∈ q.cyclic) (hX : X ∈ q.isolates J)
    (full : ∀ p ∈ q.terminals J, p ≠ X → p ∈ usable R.graph J X)
    (huJ : u ∈ J) (hu : u ∈ q.ordinary) (he : R.graph.Adj u X) :
    2 ≤ ((q.terminals J).erase X \ q.marked J).card := by
  set G := core R.graph J with hG
  set L := (J.erase u).erase X with hL
  have hJb := (mem_filter.mp hj).1
  have hb : Biconnected G J := (mem_filter.mp hj).2.core_biconnected
  obtain ⟨hXT,hXi⟩ := mem_filter.mp hX
  have hXJ : X ∈ J := (mem_sdiff.mp hXT).1
  have hXo : X ∉ q.ordinary := (mem_sdiff.mp hXT).2
  have huX : u ≠ X := fun h => hXo (h ▸ hu)
  obtain ⟨hna,hsep⟩ := q.chord_isolate_sep hXi huJ hu he
  have hdu : (J.filter (G.Adj u)).card = 2 := by
    rw [hG,core_neighbors]; exact q.ordinary_degree hJb huJ hu
  obtain ⟨a,b,hab,haL,hbL,hba,cov⟩ := split_two hb huJ hXJ huX hdu hna hsep
  have hLJ : L ⊆ J := (erase_subset _ _).trans (erase_subset _ _)
  -- the two sides are disjoint
  have hab' : a ∉ cluster G L b := fun h => hba (by
    have := (mem_cluster.mp h).2
    exact mem_cluster.mpr ⟨hbL,this.symm⟩)
  have hdisj : Disjoint (cluster G L a) (cluster G L b) := by
    refine disjoint_left.mpr fun z hza hzb => hba ?_
    exact mem_cluster.mpr ⟨hbL,(mem_cluster.mp hza).2.trans (mem_cluster.mp hzb).2.symm⟩
  -- the only vertex of each side adjacent to `u` is the neighbour of `u` in it
  have nbu : ∀ z ∈ J, G.Adj z u → z = a ∨ z = b := by
    intro z hz h
    have : z ∈ J.filter (G.Adj u) := mem_filter.mpr ⟨hz,h.symm⟩
    rw [hab,mem_insert,mem_singleton] at this
    exact this
  have oneA : ((cluster G L a).filter (G.Adj · u)).card = 1 := by
    rw [card_eq_one]
    refine ⟨a,eq_singleton_iff_unique_mem.mpr ⟨mem_filter.mpr ⟨cluster_self G haL,?_⟩,?_⟩⟩
    · have : a ∈ J.filter (G.Adj u) := by rw [hab]; exact mem_insert_self _ _
      exact (mem_filter.mp this).2.symm
    · intro z hz
      obtain ⟨hzc,hzu⟩ := mem_filter.mp hz
      rcases nbu z (hLJ (mem_cluster.mp hzc).1) hzu with h|h
      · exact h
      · exact absurd (h ▸ hzc) hba
  have oneB : ((cluster G L b).filter (G.Adj · u)).card = 1 := by
    rw [card_eq_one]
    refine ⟨b,eq_singleton_iff_unique_mem.mpr ⟨mem_filter.mpr ⟨cluster_self G hbL,?_⟩,?_⟩⟩
    · have : b ∈ J.filter (G.Adj u) := by rw [hab]; exact mem_insert_of_mem (mem_singleton_self _)
      exact (mem_filter.mp this).2.symm
    · intro z hz
      obtain ⟨hzc,hzu⟩ := mem_filter.mp hz
      rcases nbu z (hLJ (mem_cluster.mp hzc).1) hzu with h|h
      · exact absurd (h ▸ hzc) hab'
      · exact h
  let U := (q.terminals J).erase X \ q.marked J
  have missing (c : Piece n) (one : ((cluster G L c).filter (G.Adj · u)).card = 1) :
      ∃ y ∈ cluster G L c, y ∈ U := by
    by_contra! m
    let D := cluster G L c
    have sub : D ⊆ L := fun _ hv => (mem_cluster.mp hv).1
    have ns : u ∉ D := fun hv => (mem_erase.mp (mem_erase.mp (sub hv)).2).1 rfl
    have nx : X ∉ D := fun hv => (mem_erase.mp (sub hv)).1 rfl
    have deg (v) (hv : v ∈ D) :
        (v ∉ q.terminals J → (J.filter (G.Adj v)).card = 2) ∧
        (v ∈ q.terminals J → (J.filter (G.Adj v)).card = 3) := by
      rw [hG,core_neighbors]
      refine ⟨fun no => q.ordinary_degree hJb (hLJ (sub hv)) ?_,fun ht => ?_⟩
      · exact by_contra fun n => no (mem_sdiff.mpr ⟨hLJ (sub hv),n⟩)
      have mk : v ∈ q.marked J := by_contra fun n => m v hv
        (mem_sdiff.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp (sub hv)).1,ht⟩,n⟩)
      exact (mem_filter.mp mk).2.2.2.1
    have eq : D.filter (· ∈ q.terminals J) = D.filter (G.Adj · X) := by
      apply filter_congr
      intro v hv
      refine ⟨fun ht => ?_,fun edge => mem_sdiff.mpr ⟨hLJ (sub hv),fun vo =>
        q.isolate_core_adj hXi (hLJ (sub hv)) vo edge.symm⟩⟩
      have hv' := (mem_usable.mp (full v ht (mem_erase.mp (sub hv)).1)).2
      exact (show G.Adj X v from hv').symm
    have parity := side_parity (sub.trans hLJ) huJ hXJ ns nx huX cluster_nb one deg
    rw [eq] at parity
    omega
  obtain ⟨v,hv,hv'⟩ := missing a oneA
  obtain ⟨w,hw,hw'⟩ := missing b oneB
  have ne : v ≠ w := fun e => disjoint_left.mp hdisj (e ▸ hv) hw
  have sub : ({v,w} : Finset _) ⊆ U := by
    intro y hy
    simp only [mem_insert,mem_singleton] at hy
    rcases hy with rfl|rfl <;> assumption
  simpa [ne] using card_le_card sub

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.missing_marks_of_chord
