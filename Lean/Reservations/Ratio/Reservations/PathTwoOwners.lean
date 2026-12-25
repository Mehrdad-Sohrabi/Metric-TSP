import Reservations.PathStopOne

/-!
# At most one owner in the special block

In the special block (every terminal marked, `a = 0`, `p = q = 2`), the following
argument rules out two ordinary vertices with chords to the two distinct isolates.
It does not assert that even one such vertex exists. Each such chord leaves sides with two and three terminals; the
second isolate lies on the three-terminal side of the first chord (it has three terminal
neighbours), and so does the second chord's ordinary end (the isolate property). The first
chord's two-terminal side together with the first isolate then forms the three-terminal side of
the second chord, and a parity count on the second chord's two-terminal side gives the second
isolate a neighbour on the first chord's two-terminal side, across the separation.

Since every owner has a chord to its own set of pendant isolates, and these sets are disjoint,
the special block has at most one owner. With one stop per owner this is the hypothesis of
`block_budget_stopsU1`.
-/
noncomputable section
namespace Reservations.Bands.Residual
open Finset Classical RecursiveTSP.Price.Exposure
set_option maxHeartbeats 1600000

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {J S T : Finset V} {u w : V}

/-- A region whose outside neighbours are `u` (once) and `w`, with degrees two off `T` and three
on `T`: its vertices in `T`, plus one, plus its edges to `w`, are even in number. -/
theorem side_parity (hSJ : S ⊆ J) (huJ : u ∈ J) (hwJ : w ∈ J) (huS : u ∉ S) (hwS : w ∉ S)
    (huw : u ≠ w)
    (closed : ∀ v ∈ S, ∀ z ∈ J, G.Adj v z → z ∈ S ∨ z = u ∨ z = w)
    (one : (S.filter (G.Adj · u)).card = 1)
    (deg : ∀ v ∈ S, (v ∉ T → (J.filter (G.Adj v)).card = 2) ∧
      (v ∈ T → (J.filter (G.Adj v)).card = 3)) :
    ((S.filter (· ∈ T)).card + 1 + (S.filter (G.Adj · w)).card) % 2 = 0 := by
  have hsplit := directed_split G hSJ
  have hcount := directed_count G S J
  have hout : directed G S (J \ S) = directed G S {u,w} := by
    ext ⟨v,z⟩
    simp only [directed_mem,mem_sdiff,mem_insert,mem_singleton]
    constructor
    · rintro ⟨hv,⟨hzJ,hzS⟩,he⟩
      rcases closed v hv z hzJ he with h|h|h
      · exact absurd h hzS
      · exact ⟨hv,.inl h,he⟩
      · exact ⟨hv,.inr h,he⟩
    · rintro ⟨hv,hz,he⟩
      rcases hz with rfl|rfl
      · exact ⟨hv,⟨huJ,huS⟩,he⟩
      · exact ⟨hv,⟨hwJ,hwS⟩,he⟩
  have hpair := directed_pair (G := G) huw S
  have heven := directed_even G S
  have hsum : (∑ v ∈ S, (J.filter (G.Adj v)).card) =
      3*(S.filter (· ∈ T)).card + 2*(S.filter (· ∉ T)).card := by
    rw [← sum_filter_add_sum_filter_not S (· ∈ T),
      sum_congr rfl (fun v hv => (deg v (mem_filter.mp hv).1).2 (mem_filter.mp hv).2),
      sum_congr rfl (fun v hv => (deg v (mem_filter.mp hv).1).1 (mem_filter.mp hv).2),
      sum_const,sum_const,smul_eq_mul,smul_eq_mul]
    ring
  rw [hout] at hsplit
  obtain ⟨k,hk⟩ := heven
  omega

end Reservations.Bands.Residual

namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual Paths.Graphic
open RecursiveTSP.Price.Exposure
set_option maxHeartbeats 3000000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H : Labels q.final.card} {J : Finset (Piece n)}
  {X Y u u₂ : Piece n}

/-- The two sides of a chord from an ordinary vertex to an isolate in the special block, with
their one neighbour of the ordinary end each, and two and three terminals. -/
theorem special_sides (hj : J ∈ q.cyclic) (hall : q.terminals J ⊆ q.marked J)
    (ha : q.spare H J = 0) (hp : (q.isolates J).card = 2) (hq : (q.heavyClasses H J).card = 2)
    (hX : X ∈ q.isolates J) (huJ : u ∈ J) (hu : u ∈ q.ordinary) (he : R.graph.Adj u X) :
    ∃ p₀ q₀ : Piece n,
      (J.erase u).erase X ⊆ cluster (core R.graph J) ((J.erase u).erase X) p₀ ∪
        cluster (core R.graph J) ((J.erase u).erase X) q₀ ∧
      Disjoint (cluster (core R.graph J) ((J.erase u).erase X) p₀)
        (cluster (core R.graph J) ((J.erase u).erase X) q₀) ∧
      ((cluster (core R.graph J) ((J.erase u).erase X) p₀).filter
        ((core R.graph J).Adj · u)).card = 1 ∧
      ((cluster (core R.graph J) ((J.erase u).erase X) q₀).filter
        ((core R.graph J).Adj · u)).card = 1 ∧
      (cluster (core R.graph J) ((J.erase u).erase X) p₀ ∩ q.terminals J).card = 2 ∧
      (cluster (core R.graph J) ((J.erase u).erase X) q₀ ∩ q.terminals J).card = 3 := by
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
  have hab' : a ∉ cluster G L b := fun h => hba (by
    have := (mem_cluster.mp h).2
    exact mem_cluster.mpr ⟨hbL,this.symm⟩)
  have hdisj : Disjoint (cluster G L a) (cluster G L b) := by
    refine disjoint_left.mpr fun z hza hzb => hba ?_
    exact mem_cluster.mpr ⟨hbL,(mem_cluster.mp hza).2.trans (mem_cluster.mp hzb).2.symm⟩
  have deg : ∀ v ∈ L, ((J.filter (G.Adj v)).card = 2 ∧ ¬ G.Adj v X) ∨
      (J.filter (G.Adj v)).card = 3 := by
    intro v hv
    have hvJ := hLJ hv
    by_cases ho : v ∈ q.ordinary
    · refine .inl ⟨?_,fun h => q.isolate_core_adj hXi hvJ ho h.symm⟩
      rw [hG,core_neighbors]; exact q.ordinary_degree hJb hvJ ho
    · have hm := hall (mem_sdiff.mpr ⟨hvJ,ho⟩)
      refine .inr ?_
      rw [hG,core_neighbors]
      exact (mem_filter.mp hm).2.2.2.1
  have three_term : ∀ v ∈ L, (J.filter (G.Adj v)).card = 3 → v ∈ q.terminals J := by
    intro v hv h3
    refine mem_sdiff.mpr ⟨hLJ hv,fun ho => ?_⟩
    have h2 : (J.filter (G.Adj v)).card = 2 := by
      rw [hG,core_neighbors]; exact q.ordinary_degree hJb (hLJ hv) ho
    omega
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
    · have : b ∈ J.filter (G.Adj u) := by
        rw [hab]; exact mem_insert_of_mem (mem_singleton_self _)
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
  have hA2 := fA.trans (card_le_card tA)
  have hB2 := fB.trans (card_le_card tB)
  -- six terminals, five of them in the two sides
  have hT : (q.terminals J).card = 6 := by
    have := ha
    unfold spare at this
    rw [hp,hq] at this
    omega
  have huT : u ∉ q.terminals J := fun h => (mem_sdiff.mp h).2 hu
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
      rcases cov z hzL with h|h
      · exact .inl ⟨h,ht⟩
      · exact .inr ⟨h,ht⟩
  have hcard := card_union_of_disjoint (disjoint_of_subset_left inter_subset_left
    (disjoint_of_subset_right inter_subset_left hdisj))
    (s := cluster G L a ∩ q.terminals J) (t := cluster G L b ∩ q.terminals J)
  rw [hsplit,card_erase_of_mem hXT,hT] at hcard
  rcases (show (cluster G L a ∩ q.terminals J).card = 2 ∨
      (cluster G L a ∩ q.terminals J).card = 3 by omega) with h|h
  · exact ⟨a,b,fun z hz => mem_union.mpr (cov z hz),hdisj,oneA,oneB,h,by omega⟩
  · refine ⟨b,a,fun z hz => ?_,hdisj.symm,oneB,oneA,by omega,h⟩
    rcases cov z hz with h'|h'
    · exact mem_union_right _ h'
    · exact mem_union_left _ h'

/-- The core neighbours of an isolate are terminals. -/
theorem isolate_nbr_terminal (hY : Y ∈ q.isolates J) {z : Piece n} (hzJ : z ∈ J)
    (hz : (core R.graph J).Adj Y z) : z ∈ q.terminals J :=
  mem_sdiff.mpr ⟨hzJ,fun ho => q.isolate_core_adj (mem_filter.mp hY).2 hzJ ho hz⟩

/-- In the special block no two distinct ordinary vertices carry chords to the two isolates. -/
theorem two_owners (hj : J ∈ q.cyclic) (hall : q.terminals J ⊆ q.marked J)
    (ha : q.spare H J = 0) (hp : (q.isolates J).card = 2) (hq : (q.heavyClasses H J).card = 2)
    (hX : X ∈ q.isolates J) (hY : Y ∈ q.isolates J) (hXY : X ≠ Y)
    (huJ : u ∈ J) (hu : u ∈ q.ordinary) (he : R.graph.Adj u X)
    (hu₂J : u₂ ∈ J) (hu₂ : u₂ ∈ q.ordinary) (he₂ : R.graph.Adj u₂ Y) (hne : u ≠ u₂) : False := by
  obtain ⟨p₀,q₀,cov₁,disj₁,oneP,oneQ,tP,tQ⟩ :=
    q.special_sides hj hall ha hp hq hX huJ hu he
  obtain ⟨p₁,q₁,cov₂,disj₂,oneP',oneQ',tP',tQ'⟩ :=
    q.special_sides hj hall ha hp hq hY hu₂J hu₂ he₂
  set G := core R.graph J with hG
  set Tm := q.terminals J with hTm
  set L₁ := (J.erase u).erase X with hL₁
  set L₂ := (J.erase u₂).erase Y with hL₂
  have hJb := (mem_filter.mp hj).1
  have hb : Biconnected G J := (mem_filter.mp hj).2.core_biconnected
  have hXT : X ∈ Tm := (mem_filter.mp hX).1
  have hYT : Y ∈ Tm := (mem_filter.mp hY).1
  have hXJ : X ∈ J := (mem_sdiff.mp hXT).1
  have hYJ : Y ∈ J := (mem_sdiff.mp hYT).1
  have hXo : X ∉ q.ordinary := (mem_sdiff.mp hXT).2
  have hYo : Y ∉ q.ordinary := (mem_sdiff.mp hYT).2
  have huX : u ≠ X := fun h => hXo (h ▸ hu)
  have huY : u ≠ Y := fun h => hYo (h ▸ hu)
  have hu₂X : u₂ ≠ X := fun h => hXo (h ▸ hu₂)
  have hu₂Y : u₂ ≠ Y := fun h => hYo (h ▸ hu₂)
  have hL₁J : L₁ ⊆ J := (erase_subset _ _).trans (erase_subset _ _)
  have hL₂J : L₂ ⊆ J := (erase_subset _ _).trans (erase_subset _ _)
  have degT : ∀ v ∈ J, v ∈ Tm → (J.filter (G.Adj v)).card = 3 := by
    intro v hv ht
    rw [hG,core_neighbors]
    exact (mem_filter.mp (hall ht)).2.2.2.1
  have degO : ∀ v ∈ J, v ∈ q.ordinary → (J.filter (G.Adj v)).card = 2 := by
    intro v hv ho
    rw [hG,core_neighbors]; exact q.ordinary_degree hJb hv ho
  -- the sides of the first chord
  set P := cluster G L₁ p₀ with hP
  set Q := cluster G L₁ q₀ with hQ
  have hPL : P ⊆ L₁ := fun v hv => (mem_cluster.mp hv).1
  have hQL : Q ⊆ L₁ := fun v hv => (mem_cluster.mp hv).1
  have clP : ∀ v ∈ P, ∀ z ∈ J, G.Adj v z → z ∈ P ∨ z = u ∨ z = X := cluster_nb
  have clQ : ∀ v ∈ Q, ∀ z ∈ J, G.Adj v z → z ∈ Q ∨ z = u ∨ z = X := cluster_nb
  have hYL₁ : Y ∈ L₁ := mem_erase.mpr ⟨hXY.symm,mem_erase.mpr ⟨huY.symm,hYJ⟩⟩
  -- the second isolate is on the three-terminal side
  have hYQ : Y ∈ Q := by
    rcases mem_union.mp (cov₁ hYL₁) with h|h
    · exfalso
      have hsub : J.filter (G.Adj Y) ⊆ ((P ∩ Tm).erase Y) ∪ {X} := by
        intro z hz
        obtain ⟨hzJ,hYz⟩ := mem_filter.mp hz
        have hzT := q.isolate_nbr_terminal hY hzJ hYz
        rcases clP Y h z hzJ hYz with h'|h'|h'
        · exact mem_union_left _ (mem_erase.mpr ⟨hYz.ne.symm,mem_inter.mpr ⟨h',hzT⟩⟩)
        · exact absurd (h' ▸ hzT) (fun ht => (mem_sdiff.mp ht).2 hu)
        · exact mem_union_right _ (mem_singleton.mpr h')
      have h1 := card_le_card hsub
      have h2 := card_union_le ((P ∩ Tm).erase Y) {X}
      have h3 : ((P ∩ Tm).erase Y).card = 1 := by
        rw [card_erase_of_mem (mem_inter.mpr ⟨h,hYT⟩),tP]
      rw [degT Y hYJ hYT,card_singleton] at *
      omega
    · exact h
  -- so is the second ordinary end, by the isolate property of the first isolate
  have hu₂L₁ : u₂ ∈ L₁ := mem_erase.mpr ⟨hu₂X,mem_erase.mpr ⟨hne.symm,hu₂J⟩⟩
  have hu₂Q : u₂ ∈ Q := by
    rcases mem_union.mp (cov₁ hu₂L₁) with h|h
    · exfalso
      -- then the chord `u₂ Y` joins the two sides and `u` becomes usable for `X`
      have reachP : ∀ v ∈ P, (remaining R.graph L₁).Reachable p₀ v := fun v hv =>
        (mem_cluster.mp hv).2.mono (remaining_le core_le L₁)
      have reachQ : ∀ v ∈ Q, (remaining R.graph L₁).Reachable q₀ v := fun v hv =>
        (mem_cluster.mp hv).2.mono (remaining_le core_le L₁)
      have link : (remaining R.graph L₁).Reachable p₀ q₀ :=
        ((reachP u₂ h).trans (show (remaining R.graph L₁).Adj u₂ Y from
          ⟨he₂,hu₂L₁,hYL₁⟩).reachable).trans (reachQ Y hYQ).symm
      have hc : connectedOn R.graph ((J.erase X).erase u) := by
        rw [erase_right_comm]
        intro v hv w hw
        have rv : (remaining R.graph L₁).Reachable p₀ v := by
          rcases mem_union.mp (cov₁ hv) with h'|h'
          · exact reachP v h'
          · exact link.trans (reachQ v h')
        have rw' : (remaining R.graph L₁).Reachable p₀ w := by
          rcases mem_union.mp (cov₁ hw) with h'|h'
          · exact reachP w h'
          · exact link.trans (reachQ w h')
        exact rv.symm.trans rw'
      exact disjoint_left.mp (mem_filter.mp hX).2 (mem_usable.mpr ⟨huJ,he.symm,hc⟩) hu
    · exact h
  -- the sides of the second chord
  set P' := cluster G L₂ p₁ with hP'
  set Q' := cluster G L₂ q₁ with hQ'
  have hP'L : P' ⊆ L₂ := fun v hv => (mem_cluster.mp hv).1
  have hQ'L : Q' ⊆ L₂ := fun v hv => (mem_cluster.mp hv).1
  have clP' : ∀ v ∈ P', ∀ z ∈ J, G.Adj v z → z ∈ P' ∨ z = u₂ ∨ z = Y := cluster_nb
  -- the first two-terminal side and the first isolate lie together on one side of the second
  have hPL₂ : P ⊆ L₂ := by
    intro v hv
    have hvL := hPL hv
    refine mem_erase.mpr ⟨fun h => ?_,mem_erase.mpr ⟨fun h => ?_,hL₁J hvL⟩⟩
    · exact disjoint_left.mp disj₁ hv (h ▸ hYQ)
    · exact disjoint_left.mp disj₁ hv (h ▸ hu₂Q)
  have hXL₂ : X ∈ L₂ := mem_erase.mpr ⟨hXY,mem_erase.mpr ⟨hu₂X.symm,hXJ⟩⟩
  have start_mem : ∀ {A : Finset (Piece n)} {a z : Piece n}, z ∈ A →
      (remaining G A).Reachable a z → a ∈ A := by
    intro A a z hz hr
    obtain ⟨w⟩ := hr
    cases w with
    | nil => exact hz
    | cons h _ => exact h.2.1
  have hp₀P : p₀ ∈ P := by
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (P ∩ Tm).card by omega)
    obtain ⟨hzL,hr⟩ := mem_cluster.mp (mem_inter.mp hz).1
    exact mem_cluster.mpr ⟨start_mem hzL hr,SimpleGraph.Reachable.refl _⟩
  have inP : ∀ v ∈ P, (remaining G L₂).Reachable p₀ v := by
    intro v hv
    have key := propagate_reachable (mem_cluster.mp hv).2
      (fun z => z ∈ P ∧ (remaining G L₂).Reachable p₀ z)
      ⟨hp₀P,SimpleGraph.Reachable.refl _⟩ (by
        rintro z w ⟨hzP,hrz⟩ ⟨hzw,hzL,hwL⟩
        have hwP : w ∈ P := mem_cluster.mpr ⟨hwL,(mem_cluster.mp hzP).2.trans
          (show (remaining G L₁).Adj z w from ⟨hzw,hzL,hwL⟩).reachable⟩
        exact ⟨hwP,hrz.trans (show (remaining G L₂).Adj z w from
          ⟨hzw,hPL₂ hzP,hPL₂ hwP⟩).reachable⟩)
    exact key.2
  obtain ⟨v₀,hv₀,hv₀X⟩ := region_exit hb (s := u) (P := P) (w := X) huJ
    (hPL.trans hL₁J) (fun h => (mem_erase.mp (mem_erase.mp (hPL h)).2).1 rfl) hYJ
    (fun h => disjoint_left.mp disj₁ h hYQ) huY.symm
    ⟨p₀,hp₀P⟩ clP
  have hX_reach : (remaining G L₂).Reachable p₀ X :=
    (inP v₀ hv₀).trans (show (remaining G L₂).Adj v₀ X from ⟨hv₀X,hPL₂ hv₀,hXL₂⟩).reachable
  -- which side of the second chord is that?
  have side_of : ∀ C : Finset (Piece n), (∃ c₀, C = cluster G L₂ c₀) → p₀ ∈ C →
      P ⊆ C ∧ X ∈ C := by
    rintro C ⟨c₀,rfl⟩ hp
    have hrc := (mem_cluster.mp hp).2
    refine ⟨fun v hv => mem_cluster.mpr ⟨hPL₂ hv,hrc.trans (inP v hv)⟩,
      mem_cluster.mpr ⟨hXL₂,hrc.trans hX_reach⟩⟩
  have hsubT : ∀ C : Finset (Piece n), P ⊆ C → X ∈ C →
      insert X (P ∩ Tm) ⊆ C ∩ Tm := by
    intro C hPC hXC z hz
    rcases mem_insert.mp hz with rfl|hz
    · exact mem_inter.mpr ⟨hXC,hXT⟩
    · exact mem_inter.mpr ⟨hPC (mem_inter.mp hz).1,(mem_inter.mp hz).2⟩
  have hXnP : X ∉ P ∩ Tm := fun h => (mem_erase.mp (hPL (mem_inter.mp h).1)).1 rfl
  have hins : (insert X (P ∩ Tm)).card = 3 := by rw [card_insert_of_notMem hXnP,tP]
  have hp₀L₂ := hPL₂ hp₀P
  have hQ'T : Q' ∩ Tm = insert X (P ∩ Tm) := by
    rcases mem_union.mp (cov₂ hp₀L₂) with h|h
    · exfalso
      obtain ⟨hPC,hXC⟩ := side_of P' ⟨p₁,rfl⟩ h
      have := card_le_card (hsubT P' hPC hXC)
      omega
    · obtain ⟨hPC,hXC⟩ := side_of Q' ⟨q₁,rfl⟩ h
      exact (eq_of_subset_of_card_le (hsubT Q' hPC hXC) (by omega)).symm
  -- parity on the second chord's two-terminal side
  have hYL₂ : Y ∉ L₂ := fun h => (mem_erase.mp h).1 rfl
  have hu₂L₂ : u₂ ∉ L₂ := fun h => (mem_erase.mp (mem_erase.mp h).2).1 rfl
  have par := side_parity (G := G) (T := Tm) (hP'L.trans hL₂J) hu₂J hYJ
    (fun h => hu₂L₂ (hP'L h)) (fun h => hYL₂ (hP'L h)) hu₂Y clP' oneP' (by
      intro v hv
      have hvJ := hL₂J (hP'L hv)
      refine ⟨fun hT => degO v hvJ (by_contra fun ho => hT (mem_sdiff.mpr ⟨hvJ,ho⟩)),
        fun hT => degT v hvJ hT⟩)
  rw [filter_mem_eq_inter,tP'] at par
  have hYP'le : (P'.filter (G.Adj · Y)).card ≤ 2 := by
    rw [← tP']
    refine card_le_card fun v hv => ?_
    obtain ⟨hvP,hvY⟩ := mem_filter.mp hv
    exact mem_inter.mpr ⟨hvP,q.isolate_nbr_terminal hY (hL₂J (hP'L hvP)) hvY.symm⟩
  have hYP' : (P'.filter (G.Adj · Y)).card = 1 := by omega
  -- so the second isolate has two neighbours on the other side, one of them in `P`
  have hYsplit : J.filter (G.Adj Y) ⊆ P'.filter (G.Adj · Y) ∪ Q'.filter (G.Adj · Y) := by
    intro z hz
    obtain ⟨hzJ,hYz⟩ := mem_filter.mp hz
    have hzu₂ : z ≠ u₂ := fun h => hu₂ |> fun ho =>
      q.isolate_core_adj (mem_filter.mp hY).2 hu₂J ho (h ▸ hYz)
    have hzL : z ∈ L₂ := mem_erase.mpr ⟨hYz.ne.symm,mem_erase.mpr ⟨hzu₂,hzJ⟩⟩
    rcases mem_union.mp (cov₂ hzL) with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨h,hYz.symm⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨h,hYz.symm⟩)
  have h3 := (card_le_card hYsplit).trans (card_union_le _ _)
  rw [degT Y hYJ hYT,hYP'] at h3
  have hQ'2 : 2 ≤ (Q'.filter (G.Adj · Y)).card := by omega
  have hsubQ' : Q'.filter (G.Adj · Y) ⊆ insert X (P ∩ Tm) := by
    rw [← hQ'T]
    intro v hv
    obtain ⟨hvQ,hvY⟩ := mem_filter.mp hv
    exact mem_inter.mpr ⟨hvQ,q.isolate_nbr_terminal hY (hL₂J (hQ'L hvQ)) hvY.symm⟩
  obtain ⟨z,hz,hzX⟩ : ∃ z ∈ Q'.filter (G.Adj · Y), z ≠ X := by
    by_contra hcon
    push Not at hcon
    have : Q'.filter (G.Adj · Y) ⊆ {X} := fun v hv => mem_singleton.mpr (hcon v hv)
    have := card_le_card this
    rw [card_singleton] at this
    omega
  have hzP : z ∈ P := by
    rcases mem_insert.mp (hsubQ' hz) with h|h
    · exact absurd h hzX
    · exact (mem_inter.mp h).1
  -- but `Y` is on the other side of the first chord
  have hzJ := hL₁J (hPL hzP)
  rcases clQ Y hYQ z hzJ ((mem_filter.mp hz).2.symm) with h|h|h
  · exact disjoint_left.mp disj₁ hzP h
  · exact (mem_erase.mp (mem_erase.mp (hPL hzP)).2).1 h
  · exact (mem_erase.mp (hPL hzP)).1 h

end Reservations.Bands.Region.Schedule
