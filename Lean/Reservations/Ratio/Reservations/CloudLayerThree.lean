import Reservations.CloudDensityLift
import Reservations.CloudDensityExchange

/-!
# Loops and bridges after suppressing ordinary strings

A solid set supported on one string is empty. At a terminal touched
by a solid set, two different strings must arrive, since the two ends
of each string have different terminals. Thus every representative
has positive rank. On the active representatives deletion of one
edge preserves rank by the detour in the cycle support.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.RimSelection
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Density
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J A : Finset (Piece n)} {U V W : Piece n}
  {H T S : Labels q.final.card} {e : Label q.final.card}
  {C : q.CutPool J} (L : q.RimSelection J T)

private theorem same_terminal (hj : q.relevant J) (ha : A ∈ q.strings J)
    (hu : (U,W) ∈ q.ends J A) (hv : (V,W) ∈ q.ends J A) : U = V := by
  obtain ⟨p,r,ne,he⟩ := q.string_ends hj.1 (q.rim_two hj) ha
  rw [he,mem_insert,mem_singleton] at hu hv
  rcases hu with hu|hu <;> rcases hv with hv|hv
  · exact congrArg Prod.fst (hu.trans hv.symm)
  · exact (ne ((show p.2 = W from (congrArg Prod.snd hu).symm).trans (congrArg Prod.snd hv))).elim
  · exact (ne ((show p.2 = W from (congrArg Prod.snd hv).symm).trans (congrArg Prod.snd hu))).elim
  exact congrArg Prod.fst (hu.trans hv.symm)

private theorem touching_end (hj : q.relevant J) (hc : C.pool ⊆ L.base ∪ {e})
    (ht : W ∈ q.terminals J) (hadj : (q.indexed C.pool).Adj W U) :
    (U,W) ∈ q.ends J (L.string e) := by
  have hi : U ∈ C.interior := by
    have hw := (q.vertices_of_adj C.in_block hadj).2
    obtain ⟨i,j,rfl,rfl,ha⟩ := q.indexed_mono C.sub hadj
    exact mem_inter.mpr ⟨hw,(q.pool_core hj.1 (edgeGraph_adj.mp ha).1 ha.ne).2.resolve_left
      (mem_sdiff.mp ht).2⟩
  obtain ⟨p,hp,hu⟩ := mem_biUnion.mp (L.interior_selected hj hc hi)
  rw [mem_singleton] at hp
  subst p
  exact directed_mem.mpr ⟨hu,ht,
    (mem_usable.mp (q.indexed_pool_core hj.1 (q.indexed_mono C.sub hadj.symm))).2⟩

theorem one_solid_empty (hj : q.relevant J) (he : e ∈ L.E) (hc : C.pool ⊆ L.base ∪ {e}) :
    C.pool = ∅ := by
  by_contra no
  obtain ⟨W,hW⟩ := q.solid_meets hj.1 C.sub C.solid (nonempty_iff_ne_empty.mpr no)
    (card_pos.mp (by have := q.rim_two hj; omega))
  obtain ⟨hw,ht⟩ := mem_inter.mp hW
  obtain ⟨_,U,hu⟩ := mem_filter.mp hw
  obtain ⟨i,j,rfl,rfl,adj⟩ := hu
  obtain ⟨V,_,hv,ne,_⟩ := q.avoid_label C.in_block C.solid (edgeGraph_adj.mp adj).1
  exact ne (same_terminal hj (L.string_mem hj he) (L.touching_end hj hc ht hv)
    (L.touching_end hj hc ht (q.indexed_adj.mpr adj)))

theorem loopless (hj : q.relevant J) : Loopless L.base L.E := by
  intro e he
  have sub : L.base ∪ {e} ⊆ q.heavyPool J :=
    union_subset sdiff_subset (singleton_subset_iff.mpr (L.E_sub he))
  obtain ⟨C,hc,low⟩ := q.prune hj sub
  rw [L.one_solid_empty hj he hc,card_empty,Nat.cast_zero,card_union_of_disjoint
    (L.base_disjoint.mono_right (singleton_subset_iff.mpr he)),card_singleton,
    Nat.cast_add,Nat.cast_one] at low
  have hf : L.base ⊆ TSPGap.edgeFinset q.final.card :=
    (sdiff_subset.trans inter_subset_right).trans ((q.block_sub _).trans q.F_sub)
  obtain ⟨B,hB,_⟩ := Paths.Graphic.extend hf (empty_subset _)
    (by rw [edgeGraph_empty]; exact isAcyclic_bot)
  rw [rank]
  linarith only [low,(Nat.cast_le (α:=ℝ)).mpr (card_le_card hB.sub),
    hB.count hf,Nat.cast_nonneg (α:=ℝ) C.tree.card]

def active := L.E ∩ (q.circuit J).pool

theorem support_sub : (q.circuit J).pool ⊆ L.base ∪ L.active := by
  intro e he
  by_cases hit : e ∈ L.E
  · exact mem_union_right _ (mem_inter.mpr ⟨hit,he⟩)
  exact mem_union_left _ (mem_sdiff.mpr ⟨(q.circuit J).sub he,hit⟩)

theorem active_bridgeless : Bridgeless L.base L.active := by
  intro e he
  have sub : L.base ∪ L.active.erase e ⊆ L.base ∪ L.active :=
    union_subset_union_right (erase_subset _ _)
  have h : (edgeGraph (L.base ∪ L.active.erase e)).Reachable =
      (edgeGraph (L.base ∪ L.active)).Reachable := by
    funext i j
    apply propext
    refine ⟨fun hit => hit.mono (edgeGraph_mono sub),fun hit => ?_⟩
    refine propagate_reachable hit ((edgeGraph (L.base ∪ L.active.erase e)).Reachable i) (.refl _) ?_
    intro u v reach huv
    apply reach.trans
    by_cases eq : s(u,v) = e
    · subst e
      have path : ((edgeGraph (q.circuit J).pool).deleteEdges {s(u,v)}).Reachable u v :=
        by_contra fun no => (q.circuit J).solid _ (mem_inter.mp he).2 (isBridge_iff.mpr no)
      refine path.mono ?_
      intro a b ha
      obtain ⟨h₁,h₂⟩ := deleteEdges_adj.mp ha
      obtain ⟨h₃,h₄⟩ := edgeGraph_adj.mp h₁
      refine edgeGraph_adj.mpr ⟨?_,h₄⟩
      rcases mem_union.mp (L.support_sub h₃) with base|act
      · exact mem_union_left _ base
      exact mem_union_right _ (mem_erase.mpr ⟨fun h => h₂ (Set.mem_singleton_iff.mpr h),act⟩)
    refine (edgeGraph_adj.mpr ⟨?_,huv.ne⟩).reachable
    rcases mem_union.mp (edgeGraph_adj.mp huv).1 with base|act
    · exact mem_union_left _ base
    exact mem_union_right _ (mem_erase.mpr ⟨eq,act⟩)
  rw [rank,rank,numComp_eq_of_reachable_eq h]

theorem bridgeless (all : L.E ⊆ (q.circuit J).pool) : Bridgeless L.base L.E := by
  have h := L.active_bridgeless
  rwa [active,inter_eq_left.mpr all] at h

theorem large_three (hj : q.relevant J) (hr : rank L.base L.E = 3)
    (hc : 5 ≤ (q.strings J).card) (all : L.E ⊆ (q.circuit J).pool) :
    Large L.base L.E := by
  have he : L.E.card = (q.strings J).card := card_image_of_injOn (L.pick_inj hj)
  exact .inr ⟨hr,he ▸ hc,L.loopless hj,L.bridgeless all⟩

end Reservations.Bands.Region.Schedule.RimSelection
#print axioms Reservations.Bands.Region.Schedule.RimSelection.loopless
#print axioms Reservations.Bands.Region.Schedule.RimSelection.large_three
