import Reservations.PathStopFee

/-!
# A chord from an ordinary vertex to an isolate (draft line 2612)

The draft adds a stop credit in the special block `u = a = 0`, `p = q = 2` because "no owner
is possible there": deleting both ends of an owner's chord to an isolate leaves two sides,
each of which "needs three terminals but only five remain". In the Lean model a core edge is
exactly a usable adjacency, so an isolate has no ordinary core neighbour
(`isolate_core_adj`), and a chord `u X` from an ordinary vertex to an isolate is no core
edge and separates the block in `F_J` (`chord_isolate_sep`). When every terminal is marked
(degree three) each of the two sides has at least two terminals, by `far_three`; with six
terminals in the special block the sides then have exactly two and three terminals
(`owner_sides`).

The step from two to three terminals on each side is where the draft uses the structure of
owners (an owner lies on a bridge string, whose severed ends have two distinct outside direct
neighbours). The earlier example in `owner_config.py` has one heavy component with four
terminals. It has q = 1 and a = 2, so it does not contradict the special case. The
separation argument needs the two distinct two-terminal heavy components.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual Paths.Graphic
set_option maxHeartbeats 2000000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H : Labels q.final.card} {J : Finset (Piece n)}
  {X u v : Piece n}

/-- An isolate has no ordinary core neighbour: core edges are the usable adjacencies. -/
theorem isolate_core_adj (hX : q.isolate J X) (hvJ : v ∈ J) (hv : v ∈ q.ordinary) :
    ¬ (core R.graph J).Adj X v := fun h =>
  disjoint_left.mp hX (mem_usable.mpr ⟨hvJ,h.1,h.2⟩) hv

/-- A chord from an ordinary vertex to an isolate is no core edge, and its ends separate the
block in `F_J`. -/
theorem chord_isolate_sep (hX : q.isolate J X) (huJ : u ∈ J)
    (hu : u ∈ q.ordinary) (he : R.graph.Adj u X) :
    ¬ (core R.graph J).Adj u X ∧ ¬ connectedOn (core R.graph J) ((J.erase u).erase X) := by
  refine ⟨fun h => q.isolate_core_adj hX huJ hu h.symm,fun hc => ?_⟩
  have hc' : connectedOn R.graph ((J.erase X).erase u) := by
    rw [erase_right_comm]
    exact connected_mono core_le hc
  exact disjoint_left.mp hX (mem_usable.mpr ⟨huJ,he.symm,hc'⟩) hu

/-- In a cyclic block whose terminals are all marked, a chord from an ordinary vertex `u` to
an isolate `X` leaves exactly two sides, the clusters of the two core neighbours of `u` in
`J - u - X`, and each side has at least two terminals. -/
theorem chord_sides (hj : J ∈ q.cyclic) (hall : q.terminals J ⊆ q.marked J)
    (hX : X ∈ q.isolates J) (huJ : u ∈ J) (hu : u ∈ q.ordinary) (he : R.graph.Adj u X) :
    ∃ a b, (J.erase u).erase X ⊆ cluster (core R.graph J) ((J.erase u).erase X) a ∪
        cluster (core R.graph J) ((J.erase u).erase X) b ∧
      Disjoint (cluster (core R.graph J) ((J.erase u).erase X) a)
        (cluster (core R.graph J) ((J.erase u).erase X) b) ∧
      2 ≤ (cluster (core R.graph J) ((J.erase u).erase X) a ∩ q.terminals J).card ∧
      2 ≤ (cluster (core R.graph J) ((J.erase u).erase X) b ∩ q.terminals J).card := by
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
  -- degrees: ordinary vertices have degree two and miss `X`; terminals have degree three
  have deg : ∀ v ∈ L, ((J.filter (G.Adj v)).card = 2 ∧ ¬ G.Adj v X) ∨
      (J.filter (G.Adj v)).card = 3 := by
    intro v hv
    have hvJ := hLJ hv
    by_cases ho : v ∈ q.ordinary
    · refine .inl ⟨?_,fun h => q.isolate_core_adj hXi hvJ ho h.symm⟩
      rw [hG,core_neighbors]; exact q.ordinary_degree hJb hvJ ho
    · have hvT : v ∈ q.terminals J := mem_sdiff.mpr ⟨hvJ,ho⟩
      have hm := hall hvT
      refine .inr ?_
      rw [hG,core_neighbors]
      exact (mem_filter.mp hm).2.2.2.1
  have three_term : ∀ v ∈ L, (J.filter (G.Adj v)).card = 3 → v ∈ q.terminals J := by
    intro v hv h3
    refine mem_sdiff.mpr ⟨hLJ hv,fun ho => ?_⟩
    have h2 : (J.filter (G.Adj v)).card = 2 := by
      rw [hG,core_neighbors]; exact q.ordinary_degree hJb (hLJ hv) ho
    omega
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
  have fA := far_three hb huJ hXJ huX haL hbL hba oneA
    (fun v hv => deg v (mem_cluster.mp hv).1)
  have fB := far_three hb huJ hXJ huX hbL haL hab' oneB
    (fun v hv => deg v (mem_cluster.mp hv).1)
  have tA : (cluster G L a).filter (fun v => (J.filter (G.Adj v)).card = 3) ⊆
      cluster G L a ∩ q.terminals J := fun v hv =>
    mem_inter.mpr ⟨(mem_filter.mp hv).1,three_term v (mem_cluster.mp (mem_filter.mp hv).1).1
      (mem_filter.mp hv).2⟩
  have tB : (cluster G L b).filter (fun v => (J.filter (G.Adj v)).card = 3) ⊆
      cluster G L b ∩ q.terminals J := fun v hv =>
    mem_inter.mpr ⟨(mem_filter.mp hv).1,three_term v (mem_cluster.mp (mem_filter.mp hv).1).1
      (mem_filter.mp hv).2⟩
  refine ⟨a,b,fun z hz => mem_union.mpr (cov z hz),hdisj,
    fA.trans (card_le_card tA),fB.trans (card_le_card tB)⟩

/-- In the special block (every terminal marked, `a = 0`, `p = q = 2`, so six terminals) a
chord from an ordinary vertex to an isolate leaves two sides with exactly two and three
terminals. The draft's "each side needs three terminals" excludes the side with two only by
the structure of owners. -/
theorem owner_sides (hj : J ∈ q.cyclic) (hall : q.terminals J ⊆ q.marked J)
    (ha : q.spare H J = 0) (hp : (q.isolates J).card = 2) (hq : (q.heavyClasses H J).card = 2)
    (hX : X ∈ q.isolates J) (huJ : u ∈ J) (hu : u ∈ q.ordinary) (he : R.graph.Adj u X) :
    ∃ a b, (J.erase u).erase X ⊆ cluster (core R.graph J) ((J.erase u).erase X) a ∪
        cluster (core R.graph J) ((J.erase u).erase X) b ∧
      Disjoint (cluster (core R.graph J) ((J.erase u).erase X) a)
        (cluster (core R.graph J) ((J.erase u).erase X) b) ∧
      (cluster (core R.graph J) ((J.erase u).erase X) a ∩ q.terminals J).card = 2 ∧
      (cluster (core R.graph J) ((J.erase u).erase X) b ∩ q.terminals J).card = 3 := by
  obtain ⟨a,b,hcov,hdisj,h2a,h2b⟩ := q.chord_sides hj hall hX huJ hu he
  set L := (J.erase u).erase X with hL
  set G := core R.graph J with hG
  have hT : (q.terminals J).card = 6 := by
    have := ha
    unfold spare at this
    rw [hp,hq] at this
    omega
  have hXT : X ∈ q.terminals J := (mem_filter.mp hX).1
  have huT : u ∉ q.terminals J := fun h => (mem_sdiff.mp h).2 hu
  -- the terminals in the two sides are the terminals other than `X`
  have hsplit : (cluster G L a ∩ q.terminals J) ∪ (cluster G L b ∩ q.terminals J) =
      (q.terminals J).erase X := by
    ext z
    simp only [mem_union,mem_inter,mem_erase]
    constructor
    · rintro (⟨hz,ht⟩|⟨hz,ht⟩)
      · exact ⟨(mem_erase.mp (mem_cluster.mp hz).1).1,ht⟩
      · exact ⟨(mem_erase.mp (mem_cluster.mp hz).1).1,ht⟩
    · rintro ⟨hzX,ht⟩
      have hzu : z ≠ u := fun h => huT (h ▸ ht)
      have hzL : z ∈ L := mem_erase.mpr ⟨hzX,mem_erase.mpr ⟨hzu,(mem_sdiff.mp ht).1⟩⟩
      rcases mem_union.mp (hcov hzL) with h|h
      · exact .inl ⟨h,ht⟩
      · exact .inr ⟨h,ht⟩
  have hcard := card_union_of_disjoint (disjoint_of_subset_left inter_subset_left
    (disjoint_of_subset_right inter_subset_left hdisj))
    (s := cluster G L a ∩ q.terminals J) (t := cluster G L b ∩ q.terminals J)
  rw [hsplit,card_erase_of_mem hXT,hT] at hcard
  rcases (show (cluster G L a ∩ q.terminals J).card = 2 ∨
      (cluster G L a ∩ q.terminals J).card = 3 by omega) with h|h
  · exact ⟨a,b,hcov,hdisj,h,by omega⟩
  · refine ⟨b,a,fun z hz => ?_,hdisj.symm,by omega,h⟩
    rcases mem_union.mp (hcov hz) with h'|h'
    · exact mem_union_right _ h'
    · exact mem_union_left _ h'

end Reservations.Bands.Region.Schedule
