import Reservations.PathTodayClassClear
import Reservations.PathTodayLiveRank
import Reservations.PathAdvanceTraceConnected

/-! # The two rims of every intact live string in a pair class pass

Suppose a test aimed at one pole fails. There is a chord from the
testing vertex into the tree branch of that pole. The other branch
contains the opposite pole along the intact string. The two-pole
bypass joins these branches after deleting both the testing vertex
and the chord endpoint, contrary to chord separation. -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J K A : Finset (Piece n)} {U V W Z S : Piece n}
  {H T : Labels q.final.card} {C : q.CycleSet J}

theorem LocalPair.rim_testable (g : q.LocalPair H J K)
    (hK : A ⊆ K) (hC : U ∈ C.interior) (ha : A ∈ q.strings J)
    (hi : q.StringIntact T J A) (t : Forest T (q.blockEdges J))
    (hu : U ∈ A) (hv : V ∈ q.terminals J)
    (a : Interior R.graph (q.indexed T) J U V S) :
    Testable R.graph (q.indexed T) J U V S := by
  have hj := g.rel.1
  have hb := (mem_filter.mp hj).1
  obtain ⟨uj,uo⟩ := mem_inter.mp (component_sub ha hu)
  have hadj : (core R.graph J).Adj U V :=
    (mem_usable.mp (show V ∈ usable R.graph J U by rw [a.full];simp)).2
  have hv : V ∈ K ∩ q.terminals J :=
    mem_inter.mpr ⟨g.adj_in (hK hu) (mem_sdiff.mp hv).1 (.inl uo) hadj,hv⟩
  obtain ⟨Z,hz'⟩ := card_pos.mp (show 0 < ((K ∩ q.terminals J).erase V).card by
    rw [card_erase_of_mem hv,g.two]; decide)
  obtain ⟨hzv,hz⟩ := mem_erase.mp hz'
  have hf := g.far_terminal hK ha hi hu hv hz hzv a.flip
  by_contra bad
  obtain ⟨X,hx,adj,hn,hh⟩ := a.chord (q.block_spanning hb t) bad
  let D := cluster (q.indexed T) (J.erase U) S
  have hc : D ⊆ (J.erase U).erase X := by
    intro Y hy
    obtain ⟨hy,hy'⟩ := mem_cluster.mp hy
    exact mem_erase.mpr ⟨fun eq => a.flip.separated ((eq ▸ hy').trans hh.symm),hy⟩
  have hz' : Z ∈ D := mem_cluster.mpr ⟨mem_erase.mpr
    ⟨fun eq => (mem_sdiff.mp (mem_inter.mp hz).2).2 (eq.symm ▸ uo),
      (mem_sdiff.mp (mem_inter.mp hz).2).1⟩,hf⟩
  have hv' : V ∈ (J.erase U).erase X := mem_erase.mpr
    ⟨fun eq => hn (by rw [a.full,← eq];simp),a.flip.right.1⟩
  apply chord_separates (mem_filter.mp hj).2 uj a.flip.full hx adj hn
  refine Reachable.trans ?_ (g.bypass hC (hK hu) hv hz hadj hv' (hc hz')).symm
  exact (cluster_connected (q.indexed T) a.right.1 _ (cluster_self _ a.right.1)
    _ hz').mono ((remaining_le (q.indexed_le (t.sub.trans (q.block_sub J))) D).trans
      (remaining_mono _ hc))

namespace BranchForest
variable (b : q.BranchForest H T J)
include b

theorem live_rim_interior (live : A ∈ C.liveStrings H) (atV : (U,V) ∈ q.ends J A) :
    U ∈ C.interior ∧ ∃ S, Interior R.graph (q.indexed T) J U V S := by
  have hb := (mem_filter.mp b.rel.1).1
  obtain ⟨intact,Y,hy⟩ := mem_filter.mp live
  obtain ⟨ha,hkeep⟩ := q.unbroken_mem.mp intact
  obtain ⟨ua,vt,adj⟩ := directed_mem.mp atV
  obtain ⟨uj,uo⟩ := mem_inter.mp (component_sub ha ua)
  have vj := q.terminal_sub J vt
  have ui := C.whole_string ha (mem_inter.mp hy).1 (mem_inter.mp hy).2 ua
  have ti : q.StringIntact T J A := fun _ he => b.keeps (hkeep he)
  have uv := q.pole_intact_adj b.rel.1 ha ti ua vj adj
  have zero := no_new_contact b.rel.1 b.base b.tree b.keeps C.sub C.solid
    (mem_inter.mp ui).1 uo
  have lim := zero.trans (q.ordinary_small b.rel.1 b.base uj uo)
  have deg := q.ordinary_degree hb uj uo
  rw [q.neighbor_valence b.tree.sub] at lim
  have eq : usable R.graph J U = J.filter ((q.indexed T).Adj U) := by
    refine eq_of_subset_of_card_le ?_ (lim.trans_eq deg.symm)
    intro X hx
    obtain ⟨xj,e⟩ := mem_usable.mp hx
    exact mem_filter.mpr ⟨xj,q.pole_intact_adj b.rel.1 ha ti ua xj e⟩
  have full : Residual.FullAt R.graph (q.indexed T) J U :=
    ⟨uj,deg,fun X hx => by rw [eq,mem_filter,and_iff_right hx]⟩
  obtain ⟨S,a,_⟩ := full.has_other (q.indexed_forest b.tree.acyclic) vj uv
  exact ⟨ui,S,a⟩

theorem live_rim_option (ht : 3 ≤ (q.terminals J).card)
    (live : A ∈ C.liveStrings H) (small : A ∉ q.largeStrings H J)
    (atV : (U,V) ∈ q.ends J A) : V ∈ q.options T J U := by
  obtain ⟨ui,S,a⟩ := b.live_rim_interior live atV
  have intact := (mem_filter.mp live).1
  obtain ⟨ha,hkeep⟩ := q.unbroken_mem.mp intact
  obtain ⟨ua,vt,adj⟩ := directed_mem.mp atV
  have uo := (mem_inter.mp (component_sub ha ua)).2
  have vj := q.terminal_sub J vt
  obtain ⟨K,hK,ak⟩ : ∃ K ∈ q.pairClasses H J, A ⊆ K :=
    by_contra fun hn => small (mem_filter.mpr ⟨intact,hn⟩)
  have g : q.LocalPair H J K := ⟨b.rel,b.base,hK,ht⟩
  have ti : q.StringIntact T J A := fun _ he => b.keeps (hkeep he)
  exact q.options_mem.mpr ⟨vj,uo,S,a,g.rim_testable ak ui ha ti b.tree ua vt a⟩

theorem live_rim_trial (ht : 3 ≤ (q.terminals J).card)
    (live : A ∈ C.liveStrings H) (small : A ∉ q.largeStrings H J)
    (atV : V ∈ (q.ends J A).image Prod.snd) :
    (q.linksAt H V ∩ q.trialEdges T J).Nonempty := by
  obtain ⟨⟨U,W⟩,atW,eq⟩ := mem_image.mp atV
  change W = V at eq
  subst W
  have option := b.live_rim_option ht live small atW
  obtain ⟨ha,hi⟩ := q.unbroken_mem.mp (mem_filter.mp live).1
  obtain ⟨ua,vt,uv⟩ := directed_mem.mp atW
  have adj := q.pole_intact_adj b.rel.1 ha hi ua (q.terminal_sub J vt) uv
  obtain ⟨e,he,_,label⟩ := q.rim_for_terminal b.base ua vt adj
  exact ⟨e,mem_inter.mpr ⟨mem_filter.mpr ⟨he,by rw [label];simp⟩,
    mem_filter.mpr ⟨b.keeps he,U,V,option,label⟩⟩⟩

end BranchForest
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchForest.live_rim_trial
