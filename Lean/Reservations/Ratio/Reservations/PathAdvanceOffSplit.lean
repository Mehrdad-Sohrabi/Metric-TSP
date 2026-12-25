import Reservations.PathAdvanceOffInner
import Reservations.PathTodayPoles

/-!
# A failed ordinary link forces a separating isolate in a single component

An ordinary chord to a heavy isolate splits the ordinary vertex's two
usable neighbors. Follow the usable bypass up to the first non-isolated
terminal on either side. Those two terminals cannot communicate even
using all terminal chords after deletion of the target isolate.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J I : Finset (Piece n)} {U V W X Y Z L P K D : Piece n}
  {H T : Labels q.final.card} {e : Label q.final.card}

theorem isolate_side_exit (hj : J ∈ q.cyclic) (hu : U ∈ J ∩ q.ordinary)
    (wi : W ∈ q.isolates J) (vx : V ∈ usable R.graph J U) :
    ∃ P ∈ q.twoTerminals J,
      (remaining R.graph ((J.erase U).erase W)).Reachable V P := by
  obtain ⟨uj,uo⟩ := mem_inter.mp hu
  obtain ⟨vj,edge⟩ := mem_usable.mp vx
  have wt := mem_sdiff.mp (mem_filter.mp wi).1
  have we : W ∈ J.erase U := mem_erase.mpr
    ⟨fun e => wt.2 (e.symm ▸ uo),wt.1⟩
  have ve : V ∈ J.erase U := mem_erase.mpr ⟨edge.1.ne.symm,vj⟩
  have vi : V ∉ q.isolates J := fun h =>
    disjoint_left.mp (mem_filter.mp h).2 (usable_symm uj vx) uo
  have vw : V ≠ W := fun e => vi (e.symm ▸ wi)
  have path := (mem_filter.mp hj).2.core_biconnected.erase U uj V ve W we
  obtain ⟨Y,hy,wy,r⟩ := neighbor_of_reachable (core R.graph J) (J.erase U)
    (mem_erase.mpr ⟨vw,ve⟩) path
  let D := (J.erase U).erase W
  let G := remaining R.graph D
  have touch {X Z} (xi : X ∈ q.isolates J) (zj : Z ∈ D)
      (adj : (core R.graph J).Adj X Z) : Z ∈ q.terminals J := by
    have j := (mem_erase.mp (mem_erase.mp zj).2).2
    exact mem_sdiff.mpr ⟨j,disjoint_left.mp (mem_filter.mp xi).2 (mem_usable.mpr ⟨j,adj⟩)⟩
  have first : G.Reachable V Y := r.mono (Residual.remaining_le core_le _)
  let Done := ∃ P ∈ q.twoTerminals J, G.Reachable V P
  have endpt : Done ∨ (V ∈ q.terminals J ∧ G.Reachable V V) := by
    refine propagate_reachable r.symm (fun Z => Done ∨ Z ∈ q.terminals J ∧ G.Reachable V Z)
      (.inr ⟨touch wi hy wy,first⟩) ?_
    intro X Z hit step
    rcases hit with done|⟨xt,reach⟩
    · exact .inl done
    by_cases xi : X ∈ q.isolates J
    · exact .inr ⟨touch xi step.2.2 step.1,reach.trans (Adj.reachable
        (show G.Adj X Z from ⟨step.1.1,step.2⟩))⟩
    exact .inl ⟨X,mem_sdiff.mpr ⟨xt,xi⟩,reach⟩
  exact endpt.elim id fun h => ⟨V,mem_sdiff.mpr ⟨h.1,vi⟩,h.2⟩

def breaksTerminals (q : Schedule R R.children) (J : Finset (Piece n)) (W : Piece n) : Prop :=
  ∃ P ∈ q.twoTerminals J, ∃ L ∈ q.twoTerminals J,
    ¬ (remaining R.graph ((q.terminals J).erase W)).Reachable P L

theorem isolate_contact_splits (hj : J ∈ q.cyclic) (hu : U ∈ J ∩ q.ordinary)
    (wi : W ∈ q.isolates J) (uw : R.graph.Adj U W) : q.breaksTerminals J W := by
  obtain ⟨uj,uo⟩ := mem_inter.mp hu
  obtain ⟨X,Y,_,pair⟩ := card_eq_two.mp
    (q.ordinary_degree (mem_filter.mp hj).1 uj uo)
  have wx : W ∉ usable R.graph J U :=
    fun h => disjoint_left.mp (mem_filter.mp wi).2 (usable_symm uj h) uo
  have split := chord_separates (mem_filter.mp hj).2 uj pair
    (mem_sdiff.mp (mem_filter.mp wi).1).1 uw wx
  obtain ⟨P,hp,r⟩ := isolate_side_exit (V:=X) hj hu wi (by rw [pair];simp)
  obtain ⟨L,hl,t⟩ := isolate_side_exit (V:=Y) hj hu wi (by rw [pair];simp)
  have sub : (q.terminals J).erase W ⊆ (J.erase U).erase W := erase_subset_erase _
    (fun V hv => mem_erase.mpr ⟨fun eq => (mem_sdiff.mp hv).2 (eq.symm ▸ uo),
      (mem_sdiff.mp hv).1⟩)
  exact ⟨P,hp,L,hl,fun h => split (r.trans ((h.mono (remaining_mono _ sub)).trans t.symm))⟩

theorem same_component_edge (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J))
    (ht : Forest T (q.blockEdges J)) (keep : H ⊆ T) (one : (q.heavyClasses H J).card ≤ 1)
    (hu : U ∈ J ∩ q.ordinary) (hv : V ∈ J) (nv : V ∉ q.isolates J)
    (edge : (q.indexed T).Adj U V) : (q.indexed H).Adj U V := by
  have uj := (mem_inter.mp hu).1
  have un : U ∉ q.isolates J := fun h =>
    (mem_sdiff.mp (mem_filter.mp h).1).2 (mem_inter.mp hu).2
  have eq := card_le_one.mp one _ (cluster_is_heavy hj hh uj un) _ (cluster_is_heavy hj hh hv nv)
  have inU : V ∈ cluster (q.indexed H) J U := by rw [eq]; exact cluster_self _ hv
  have reach := (mem_cluster.mp inU).2
  have hJ := q.blocks.sub J (mem_filter.mp hj).1
  obtain ⟨i,j,rfl,rfl,ha⟩ := edge
  have h₁ : (edgeGraph H).Reachable i j :=
    q.indexed_reach.mpr (reach.mono (remaining_mono _ hJ))
  have he : s(i,j) ∈ H := by
    by_contra hn
    apply isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp ht.acyclic ha)
    refine h₁.mono ?_
    intro a b h
    refine deleteEdges_adj.mpr ⟨edgeGraph_mono keep h,?_⟩
    intro eq'
    exact hn ((Set.mem_singleton_iff.mp eq') ▸ (edgeGraph_adj.mp h).1)
  exact q.indexed_adj.mpr (edgeGraph_adj.mpr ⟨he,ha.ne⟩)

theorem separator_of_inner (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J))
    (ht : Forest T (q.blockEdges J)) (keep : H ⊆ T) (one : (q.heavyClasses H J).card ≤ 1)
    (pos : 1 ≤ (q.innerMiss H T J).card) : ∃ W ∈ q.isolates J, q.breaksTerminals J W := by
  by_contra! none
  have clear (U) (hu : U ∈ J ∩ q.ordinary) : (q.flags H T U).card = 0 := by
    have lt : q.valence T U ≤ q.valence H U := by
      rw [q.neighbor_valence ht.sub,q.neighbor_valence (hh.sub.trans inter_subset_right)]
      refine card_le_card fun V hv => ?_
      obtain ⟨vj,uv⟩ := mem_filter.mp hv
      have ni : V ∉ q.isolates J := fun vi =>
        none _ vi (isolate_contact_splits hj hu vi (q.indexed_le (ht.sub.trans (q.block_sub J)) uv))
      exact mem_filter.mpr ⟨vj,same_component_edge hj hh ht keep one hu vj ni uv⟩
    rw [flags,ite_eq_right (fun h => h.2.elim (fun n => n (mem_inter.mp hu).2)
      (not_lt_of_ge lt)),card_empty]
  have lim := inner_le_flags hj hh ht keep
  rw [sum_eq_zero clear] at lim
  omega

namespace PriceRun
variable {B : q.BlockTrees} {S : q.PriceSeed} (P : PriceRun S B)
  (A : RegionalDirections B P.tree) (G : Edges n)

theorem offpath_separator (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel)
    (hj : J ∈ q.cyclic) (h : 0 < P.localGap A G J)
    (ne : (q.terminals J).card ≠ (q.isolates J).card + 2)
    (one : (q.heavyClasses (B.heavy J) J).card ≤ 1) :
    ∃ W ∈ q.isolates J, q.breaksTerminals J W := by
  have hb := (mem_filter.mp hj).1
  exact separator_of_inner hj (B.basis J hb) (q.portion_forest A.tree hb)
    (B.fixed_on A.extendsFixed hb) one (P.offpath_inner A G hx hq hs hf hsat hp hj h ne).1

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.offpath_separator
