import Reservations.PathNextSummary

/-! # §6.7. Four terminals with two isolates

With one string, a marked pole touches both isolates and a marked
isolate touches every other terminal. The marked star thus connects
all three heavy components. A common neighbor of the poles is the
only possible target of an ordinary chord, so at most two tests fail.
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
  {p v u w : Piece n}

namespace Straight
variable (b : q.Straight H T J)
include b

theorem only_pair : q.LocalPair H J (J \ q.isolates J) := by
  obtain ⟨u,hu⟩ := b.g.rel.2.1
  have hc := cluster_is_heavy b.g.rel.1 b.base (mem_inter.mp hu).1
    (fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 (mem_inter.mp hu).2)
  have eq : cluster (q.indexed H) J u = J \ q.isolates J := by
    ext y
    rw [mem_cluster,mem_sdiff]
    exact ⟨fun h => ⟨h.1,fun hi => q.heavy_terminal_not_isolate b.g.rel.1 b.base hc
      (mem_cluster.mpr h) (mem_filter.mp hi).1 hi⟩,
      fun h => ⟨h.1,b.heavy_connected hu h.1 h.2⟩⟩
  rw [eq] at hc
  have := b.g.many
  exact all_pairs_of_tight b.g.rel b.base (by rw [b.g.components b.base,b.g.size])
    (by rw [b.g.size]; omega) hc

theorem direct_isolate (hp : p ∈ q.twoTerminals J) : q.directList J p ⊆ q.isolates J := by
  have pt := mem_twoTerminals hp
  have pk : p ∈ J \ q.isolates J := mem_sdiff.mpr ⟨q.terminal_sub J pt,(mem_sdiff.mp hp).2⟩
  intro v hv
  obtain ⟨vt,no⟩ := mem_sdiff.mp (b.only_pair.direct_out (mem_inter.mpr ⟨pk,pt⟩) hv)
  exact by_contra fun hn => no (mem_sdiff.mpr ⟨q.terminal_sub J vt,hn⟩)

theorem pole_star (hi : (q.isolates J).card = 2)
    (hp : p ∈ q.twoTerminals J) (hm : p ∈ q.marked J) :
    q.isolates J ⊆ usable R.graph J p := by
  have pt := mem_twoTerminals hp
  have pk : p ∈ J \ q.isolates J := mem_sdiff.mpr ⟨q.terminal_sub J pt,(mem_sdiff.mp hp).2⟩
  have cnt := b.only_pair.incidence_eq (mem_inter.mpr ⟨pk,pt⟩)
  rw [(mem_filter.mp hm).2.2.2.1] at cnt
  have le : (q.inClassStrings J (J \ q.isolates J)).card ≤ 1 :=
    (card_le_card (filter_subset _ _)).trans_eq b.single
  have eq := eq_of_subset_of_card_le (b.direct_isolate hp) (by omega)
  rw [← eq]
  exact inter_subset_left

theorem common_exit (hi : (q.isolates J).card = 2) (hm : (q.marked J).Nonempty) :
    ∃ w ∈ q.isolates J, ∀ p ∈ q.twoTerminals J, w ∈ usable R.graph J p := by
  obtain ⟨u,hu⟩ := hm
  have ut := q.mark_terminal_base J hu
  by_cases ui : u ∈ q.isolates J
  · have full := full_of_large ui (mem_filter.mp hu).2.2.2.1.ge (by rw [b.g.size,hi])
    exact ⟨u,ui,fun p hp => usable_symm (q.terminal_sub J ut)
      (full p (mem_twoTerminals hp) (fun e => (mem_sdiff.mp hp).2 (e.symm ▸ ui)))⟩
  have up : u ∈ q.twoTerminals J := mem_sdiff.mpr ⟨ut,ui⟩
  obtain ⟨v,hv,vu⟩ := b.g.another up
  have vt := mem_twoTerminals hv
  have vk : v ∈ J \ q.isolates J := mem_sdiff.mpr ⟨q.terminal_sub J vt,(mem_sdiff.mp hv).2⟩
  obtain ⟨w,hw⟩ := card_pos.mp (b.only_pair.direct_pos (mem_inter.mpr ⟨vk,vt⟩))
  have wi := b.direct_isolate hv hw
  refine ⟨w,wi,fun p hp => ?_⟩
  by_cases pu : p = u
  · subst p
    exact b.pole_star hi up hu wi
  rw [b.g.distinct up hp hv pu vu]
  exact (mem_inter.mp hw).1

theorem chord_target (hw : w ∈ q.isolates J)
    (common : ∀ p ∈ q.twoTerminals J, w ∈ usable R.graph J p)
    (hu : u ∈ J ∩ q.ordinary) (vi : v ∈ q.isolates J) (e : R.graph.Adj u v) :
    v = w := by
  by_contra ne
  have uo := (mem_inter.mp hu).2
  have uk : u ∈ J \ q.isolates J := mem_sdiff.mpr ⟨(mem_inter.mp hu).1,
    fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 uo⟩
  obtain ⟨x,hx,y,hy,_,no⟩ := b.only_pair.chord_ends uk uo
    (q.terminal_sub J (mem_filter.mp vi).1) (fun h => (mem_sdiff.mp h).2 vi) e
  have into (z) (hz : z ∈ (J \ q.isolates J) ∩ q.terminals J) :
      (remaining R.graph ((J.erase u).erase v)).Adj z w := by
    obtain ⟨zk,zt⟩ := mem_inter.mp hz
    have nz := (mem_sdiff.mp zk).2
    have wt := (mem_filter.mp hw).1
    exact ⟨(mem_usable.mp (common z (mem_sdiff.mpr ⟨zt,nz⟩))).2.1,
      mem_erase.mpr ⟨fun eq => nz (eq.symm ▸ vi),mem_erase.mpr
        ⟨fun eq => (mem_sdiff.mp zt).2 (eq.symm ▸ uo),q.terminal_sub J zt⟩⟩,
      mem_erase.mpr ⟨Ne.symm ne,mem_erase.mpr
        ⟨fun eq => (mem_sdiff.mp wt).2 (eq.symm ▸ uo),q.terminal_sub J wt⟩⟩⟩
  exact no ((into x hx).reachable.trans (into y hy).reachable.symm)

theorem marked_failures (hi : (q.isolates J).card = 2) (hm : (q.marked J).Nonempty) :
    (H \ q.trialEdges T J).card ≤ 2 ∧
      (3 ≤ (q.marked J).card → (H \ q.trialEdges T J).card = 0) := by
  obtain ⟨w,hw,common⟩ := b.common_exit hi hm
  obtain ⟨M⟩ := b.has_batch
  have target (e) (he : e ∈ H \ q.trialEdges T J) :
      w ∈ q.stake H T J (M.pick e) ∧ w ∈ q.neighbors (M.pick e) := by
    obtain ⟨v,hv,adj⟩ := (M.valid _ he).stake_chord
    have eq := b.chord_target hw common (M.valid _ he).owner (mem_filter.mp hv).1
      (q.neighbors_mem adj).2
    exact eq ▸ And.intro hv adj
  rcases (H \ q.trialEdges T J).eq_empty_or_nonempty with h|⟨e,he⟩
  · simp [h]
  have hu := (M.valid e he).owner
  have sub : H \ q.trialEdges T J ⊆ M.fiber (M.pick e) := by
    intro f hf
    refine mem_filter.mpr ⟨hf,?_⟩
    by_contra ne
    exact disjoint_left.mp (b.stake_disjoint (M.valid _ hf).owner hu ne)
      (target f hf).1 (target e he).1
  refine ⟨(card_le_card sub).trans (M.degree hu),fun h => ?_⟩
  exact ((central_of_three b.g.rel hw (by rw [b.g.size,hi]) h).no _
    (mem_inter.mp hu).1 (mem_inter.mp hu).2 (q.neighbors_mem (target e he).2).2).elim

theorem marked_connected (hi : (q.isolates J).card = 2) (hm : (q.marked J).Nonempty)
    (hx : x ∈ subtourLP n) (hq : q.Full) (o : q.Orientation H J) :
    connectedOn (q.indexed (H ∪ o.edges 0)) J := by
  obtain ⟨v,hv⟩ := hm
  obtain ⟨u,hu⟩ := b.g.rel.2.1
  let L := remaining (q.indexed (H ∪ o.edges 0)) J
  have reach (y) (hy : y ∈ J) (ny : y ∉ q.isolates J) : L.Reachable u y :=
    (b.heavy_connected hu hy ny).mono (remaining_le (q.indexed_mono subset_union_left) _)
  have star (y) (hy : y ∈ usable R.graph J v) : L.Reachable v y := by
    refine o.retained b.base b.g.rel.1 0 v (mem_filter.mp hv).1 ?_ y
      (mem_usable.mp hy).1 (mem_usable.mp hy).2
    rw [uncounted,q.mark_layer_zero hx hq b.g.rel.1]
    exact fun h => (mem_sdiff.mp h).2 hv
  have connects (y) (hy : y ∈ J) : L.Reachable v y := by
    by_cases vi : v ∈ q.isolates J
    · have full := full_of_large vi (mem_filter.mp hv).2.2.2.1.ge (by rw [b.g.size,hi])
      by_cases yt : y ∈ q.terminals J
      · by_cases eq : y = v
        · subst y
          exact Reachable.refl _
        exact star y (full y yt eq)
      obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (q.twoTerminals J).card by rw [b.g.two]; decide)
      obtain ⟨pt,pn⟩ := mem_sdiff.mp hp
      exact (star p (full p pt (fun e => pn (e.symm ▸ vi)))).trans
        ((reach p (q.terminal_sub J pt) pn).symm.trans
          (reach y hy (fun h => yt (mem_filter.mp h).1)))
    by_cases yi : y ∈ q.isolates J
    · exact star y (b.pole_star hi (mem_sdiff.mpr ⟨q.mark_terminal_base J hv,vi⟩) hv yi)
    exact (reach v (mem_filter.mp hv).1 vi).symm.trans (reach y hy yi)
  exact fun a ha y hy => (connects a ha).symm.trans (connects y hy)

end Straight

namespace PriceRun
variable (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n)

theorem two_four_paid (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (hj : J ∈ q.cyclic) (hi : (q.isolates J).card = 2)
    (four : (q.terminals J).card = 4) : P.localGap A G J ≤ 0 := by
  by_contra! h
  have hm : (q.marked J).Nonempty := card_pos.mp (Nat.pos_of_ne_zero
    (fun z => h.not_ge (P.two_isolates_paid A G hx hq hs hf hsat hp hj z hi)))
  have r := P.liveRemainder_of_pos A G hx hq hs hf hsat hp hj h
  have hr := r.prior.shape.support.shape.focused.rel
  have g : q.TwoPoles J := ⟨hr,by omega,hi.ge⟩
  have hb := (mem_filter.mp hj).1
  have hh := B.basis J hb
  have hk := g.components hh
  have b : q.Straight (B.heavy J) (q.portion P.tree J) J :=
    ⟨g,by rw [g.rank,r.prior.shape.poles g],hh,
      q.portion_forest A.tree hb,B.fixed_on A.extendsFixed hb⟩
  obtain ⟨hf₂,hf₀⟩ := b.marked_failures hi hm
  have small : (q.marked J).card ≤ 2 := by
    by_contra! large
    have zero : P.failures J = 0 := hf₀ large
    have d := r.data
    unfold liveData at d
    have test := P.height_of_pos A G hx hq hs hf hsat hr (by omega) h
    rw [four,hi,hk,zero] at d test
    have max := d.marks
    have ch := d.large
    have lv : liveCount B J = 0 := (q.circuit J).live_zero hr hh b.zero
    unfold HeightTest at test
    rcases test with test|test <;> omega
  obtain ⟨o⟩ := q.orientation (B.heavy J) hx hq hj
  have hc := q.direct_component_price hx hq hj hh (B.best J hb) o
  have count := q.completion_count hj hh (B.best J hb).toForest (B.best J hb).keeps
  rw [hk,hi] at count
  rw [clusters_all (b.marked_connected hi hm hx hq o) (q.blocks.nonempty hb),card_singleton,
    show (B.tree J \ B.heavy J).card = 2 by omega,Nat.cast_ofNat,Nat.cast_one] at hc
  have hn := P.net_failures A G hx hq hs hsat hr
  rw [hi,hk,Nat.cast_one,Nat.cast_ofNat] at hn
  have hu : (P.failures J:ℝ) ≤ 2 := by exact_mod_cast hf₂
  have hm' : ((q.marked J).card:ℝ) ≤ 2 := by exact_mod_cast small
  have ha : 0 ≤ (q.spare (B.heavy J) J:ℝ) :=
    by exact_mod_cast q.spare_nn hj hh (q.relevant_two hr)
  have hg : 0 ≤ P.groupsAt A J := by
    rw [groupsAt,dite_eq_left hj]
    exact Nat.cast_nonneg _
  rw [localGap,ite_eq_left hr.2] at h
  unfold BlockTrees.completionCap at hn
  linarith only [h,hu,hm',ha,hg,hc,hn,B.refund_nn hb,q.direct_nonneg hx hq hj,
    mul_nonneg qe_nonneg (q.hard_nn hx J),P.second_le A hx hr,P.xp_nn A G hx hq hf hb,
    q.pressureCredit_nn J,q.bridgeCreditAt_nn hx hj]

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.two_four_paid
