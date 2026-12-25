import Reservations.PathAdvanceTwo

/-!
# Separating chords when most terminals are marked

A chord from the heavy path to an isolate separates the two poles.
After removing the target, each surviving marked isolate retains at
least three terminals in its closed direct neighborhood. On at most
six terminals two such neighborhoods cannot be on opposite sides.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4200000
set_option maxRecDepth 7600
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)}
  {H T : Labels q.final.card} {B : q.BlockTrees} {S : q.PriceSeed}
  {p r u v w y z : Piece n}

theorem inside_pair (hp : p ∈ q.twoTerminals J) :
    p ∈ (J \ q.isolates J) ∩ q.terminals J := by
  obtain ⟨pt,pn⟩ := mem_sdiff.mp hp
  exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨q.terminal_sub J pt,pn⟩,pt⟩

theorem three_left (hy : y ∈ q.isolates J) (hm : y ∈ q.marked J) (w : Piece n) :
    3 ≤ (q.directRing J y ∩ (q.terminals J).erase w).card := by
  have sub : usable R.graph J y ⊆ q.terminals J := fun v hv =>
    mem_sdiff.mpr ⟨(mem_usable.mp hv).1,disjoint_left.mp (mem_filter.mp hy).2 hv⟩
  have cnt : (q.directRing J y).card = 4 := by
    rw [directRing,inter_eq_left.mpr sub,card_insert_of_notMem
      (show y ∉ usable R.graph J y from fun h => (mem_usable.mp h).2.1.ne rfl),
      (mem_filter.mp hm).2.2.2.1]
  have sub' : (q.directRing J y).erase w ⊆ q.directRing J y ∩ (q.terminals J).erase w :=
    fun _ h => mem_inter.mpr ⟨(mem_erase.mp h).2,mem_erase.mpr ⟨(mem_erase.mp h).1,
      directRing_sub (mem_filter.mp hy).1 (mem_erase.mp h).2⟩⟩
  refine le_trans ?_ (card_le_card sub')
  by_cases yes : w ∈ q.directRing J y
  · rw [card_erase_of_mem yes,cnt]
  rw [erase_eq_of_notMem yes,cnt]
  decide

namespace Straight
variable (b : q.Straight H T J)
include b

theorem pole_direct_count (hp : p ∈ q.twoTerminals J) (hm : p ∈ q.marked J) :
    2 ≤ (q.directList J p).card := by
  have cnt := b.only_pair.incidence_eq (inside_pair hp)
  rw [(mem_filter.mp hm).2.2.2.1] at cnt
  have le : (q.inClassStrings J (J \ q.isolates J)).card ≤ 1 :=
    (card_le_card (filter_subset _ _)).trans_eq b.single
  omega

theorem chord_forces (small : (q.terminals J).card ≤ 6)
    (hp : p ∈ q.twoTerminals J) (hr : r ∈ q.twoTerminals J) (pr : p ≠ r)
    (hy : y ∈ q.directList J p) (ym : y ∈ q.marked J)
    (hz : z ∈ q.directList J r) (zm : z ∈ q.marked J)
    (hu : u ∈ J ∩ q.ordinary) (wi : w ∈ q.isolates J) (e : R.graph.Adj u w) :
    y = w ∨ z = w := by
  by_contra! no
  have uo := (mem_inter.mp hu).2
  have uk : u ∈ J \ q.isolates J := mem_sdiff.mpr ⟨(mem_inter.mp hu).1,
    fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 uo⟩
  have wt := (mem_filter.mp wi).1
  have sep := b.only_pair.chord_split uk uo (q.terminal_sub J wt)
    (fun h => (mem_sdiff.mp h).2 wi) e (inside_pair hp) (inside_pair hr) pr
  have sub : (q.terminals J).erase w ⊆ (J.erase u).erase w :=
    erase_subset_erase _ (fun v h => mem_erase.mpr
      ⟨fun eq => (mem_sdiff.mp h).2 (eq.symm ▸ uo),(mem_sdiff.mp h).1⟩)
  have adj {p y} (hp : p ∈ q.twoTerminals J) (hy : y ∈ q.directList J p) (nw : y ≠ w) :
      (remaining R.graph ((J.erase u).erase w)).Adj p y :=
    ⟨(mem_usable.mp (mem_inter.mp hy).1).2.1, sub (mem_erase.mpr
      ⟨fun eq => (mem_sdiff.mp hp).2 (eq.symm ▸ wi),mem_twoTerminals hp⟩),
      sub (mem_erase.mpr ⟨nw,(mem_inter.mp hy).2⟩)⟩
  have py := adj hp hy no.1
  have rz := adj hr hz no.2
  have yz : ¬(remaining R.graph ((J.erase u).erase w)).Reachable y z :=
    fun h => sep (py.reachable.trans (h.trans rz.reachable.symm))
  have h := directRing_limit (q:=q) (J:=J) py.2.2 rz.2.2 sub yz
  have := three_left (b.direct_isolate hp hy) ym w
  have := three_left (b.direct_isolate hr hz) zm w
  have := card_erase_add_one wt
  omega

theorem chord_fixed (small : (q.terminals J).card ≤ 6)
    (hp : p ∈ q.twoTerminals J) (hm : p ∈ q.marked J)
    (hr : r ∈ q.twoTerminals J) (pr : p ≠ r)
    (marks : q.directList J p ⊆ q.marked J) (hz : z ∈ q.directList J r) (zm : z ∈ q.marked J)
    (hu : u ∈ J ∩ q.ordinary) (wi : w ∈ q.isolates J) (e : R.graph.Adj u w) :
    w = z := by
  have := b.pole_direct_count hp hm
  obtain ⟨y,hy,y',hy',ne⟩ := one_lt_card.mp (show 1 < (q.directList J p).card by omega)
  have force (a) (ha : a ∈ q.directList J p) := b.chord_forces small hp hr pr
    ha (marks ha) hz zm hu wi e
  rcases force y hy with h|h
  · exact ((force y' hy').resolve_left (fun e => ne (h.trans e.symm))).symm
  exact h.symm


theorem marked_neighbor (few : (q.terminals J \ q.marked J).card ≤ 1)
    (hp : p ∈ q.twoTerminals J) : ∃ y ∈ q.directList J p, y ∈ q.marked J := by
  by_contra! no
  have bad {y} (hy : y ∈ q.directList J p) : y ∈ q.terminals J \ q.marked J :=
    mem_sdiff.mpr ⟨(mem_inter.mp hy).2,no y hy⟩
  by_cases hm : p ∈ q.marked J
  · have hi := b.pole_direct_count hp hm
    exact (by omega : ¬(q.directList J p).card ≤ 1)
      ((card_le_card (show q.directList J p ⊆ q.terminals J \ q.marked J from
        fun _ h => bad h)).trans few)
  obtain ⟨y,hy⟩ := card_pos.mp (b.only_pair.direct_pos (inside_pair hp))
  exact (mem_usable.mp (mem_inter.mp hy).1).2.1.ne (card_le_one.mp few _
    (mem_sdiff.mpr ⟨mem_twoTerminals hp,hm⟩) _ (bad hy))

theorem crowded_target (small : (q.terminals J).card ≤ 6)
    (many : (q.terminals J).card ≤ (q.marked J).card+1) :
    ∃ z, ∀ u ∈ J ∩ q.ordinary, ∀ w ∈ q.isolates J, R.graph.Adj u w → w = z := by
  have few : (q.terminals J \ q.marked J).card ≤ 1 := by
    rw [card_sdiff_of_subset (q.mark_terminal_base J)]
    omega
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (q.twoTerminals J).card by rw [b.g.two]; decide)
  obtain ⟨r,hr,rp⟩ := b.g.another hp
  have finish {s t} (hs : s ∈ q.twoTerminals J) (ht : t ∈ q.twoTerminals J)
      (st : s ≠ t) (full : q.directRing J s ⊆ q.marked J) :
      ∃ z, ∀ u ∈ J ∩ q.ordinary, ∀ w ∈ q.isolates J, R.graph.Adj u w → w = z := by
    obtain ⟨z,hz,zm⟩ := b.marked_neighbor few ht
    have hm := full (mem_insert_self _ _)
    have marks : q.directList J s ⊆ q.marked J := fun _ h => full (mem_insert_of_mem h)
    exact ⟨z,fun _ hu _ wi e => b.chord_fixed small hs hm ht st marks hz zm hu wi e⟩
  by_cases full : q.directRing J p ⊆ q.marked J
  · exact finish hp hr rp.symm full
  by_cases full' : q.directRing J r ⊆ q.marked J
  · exact finish hr hp rp full'
  obtain ⟨z,hz,zm⟩ := not_subset.mp full
  obtain ⟨y,hy,ym⟩ := not_subset.mp full'
  have eq := card_le_one.mp few _
    (mem_sdiff.mpr ⟨directRing_sub (mem_twoTerminals hp) hz,zm⟩) _
    (mem_sdiff.mpr ⟨directRing_sub (mem_twoTerminals hr) hy,ym⟩)
  subst y
  have zp : z ∈ q.directList J p := by
    rcases mem_insert.mp hz with e|h
    · subst z
      rcases mem_insert.mp hy with e|h
      · exact (rp e.symm).elim
      exact ((mem_sdiff.mp hp).2 (b.direct_isolate hr h)).elim
    exact h
  have zi := b.direct_isolate hp zp
  have zr : z ∈ q.directList J r :=
    (mem_insert.mp hy).resolve_left (fun e => (mem_sdiff.mp hr).2 (e ▸ zi))
  have common (s) (hs : s ∈ q.twoTerminals J) : z ∈ usable R.graph J s := by
    by_cases e : s = p
    · subst s; exact (mem_inter.mp zp).1
    rw [b.g.distinct hp hs hr e rp]
    exact (mem_inter.mp zr).1
  exact ⟨z,fun _ hu _ wi e => b.chord_target zi common hu wi e⟩

theorem crowded_failures (small : (q.terminals J).card ≤ 6)
    (many : (q.terminals J).card ≤ (q.marked J).card+1) :
    (H \ q.trialEdges T J).card ≤ 2 := by
  obtain ⟨w,unique⟩ := b.crowded_target small many
  obtain ⟨M⟩ := b.has_batch
  have target (e) (he : e ∈ H \ q.trialEdges T J) : w ∈ q.stake H T J (M.pick e) := by
    obtain ⟨v,hv,adj⟩ := (M.valid _ he).stake_chord
    have eq := unique _ (M.valid _ he).owner _ (mem_filter.mp hv).1 (q.neighbors_mem adj).2
    exact eq ▸ hv
  rcases (H \ q.trialEdges T J).eq_empty_or_nonempty with h|⟨e,he⟩
  · simp [h]
  have hu := (M.valid e he).owner
  have sub : H \ q.trialEdges T J ⊆ M.fiber (M.pick e) := by
    intro f hf
    refine mem_filter.mpr ⟨hf,?_⟩
    by_contra ne
    exact disjoint_left.mp (b.stake_disjoint (M.valid _ hf).owner hu ne)
      (target f hf) (target e he)
  exact (card_le_card sub).trans (M.degree hu)

end Straight
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.Straight.crowded_failures
