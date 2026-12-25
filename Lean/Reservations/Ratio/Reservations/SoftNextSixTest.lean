import Reservations.SoftNextNoExit

/-! # Tests on intact strings in the pair class -/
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
namespace SixBlock
variable (g : q.SixBlock H J K M X)
include g
variable {A : Finset (Piece n)}

theorem unchanged (t : Forest T (q.blockEdges J))
    (keep : H ⊆ T) (hu : u ∈ K) (ho : u ∈ q.ordinary) (hv : v ∈ J)
    (adj : (q.indexed T).Adj u v) : (q.indexed H).Adj u v := by
  have hJ := q.blocks.sub J (mem_filter.mp g.k.rel.1).1
  have inK := g.no_exit hu ho hv (q.indexed_le (t.sub.trans (q.block_sub _)) adj)
  have hr := (component_connected g.k.comp _ hu _ inK).mono
    (remaining_mono _ (component_sub g.k.comp))
  obtain ⟨i,j,rfl,rfl,ha⟩ := adj
  have h₁ : (edgeGraph H).Reachable i j :=
    q.indexed_reach.mpr (hr.mono (remaining_mono _ hJ))
  have he : s(i,j) ∈ H := by
    by_contra hn
    apply isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp t.acyclic ha)
    refine h₁.mono ?_
    intro x y h
    refine deleteEdges_adj.mpr ⟨edgeGraph_mono keep h,?_⟩
    intro ht'
    exact hn ((Set.mem_singleton_iff.mp ht') ▸ (edgeGraph_adj.mp h).1)
  exact q.indexed_adj.mpr (edgeGraph_adj.mpr ⟨he,ha.ne⟩)

theorem tested (t : Forest T (q.blockEdges J)) (keep : H ⊆ T)
    (smallA : A ⊆ K) (pk : p ∈ K) (rk : r ∈ K)
    (f : q.Arm J A p r) (hi : q.StringIntact H J A)
    (hu : u ∈ A) (up : (core R.graph J).Adj u p) : p ∈ q.options T J u := by
  have hj := f.rel.1
  have ord := f.ordinary hu
  have ht : q.StringIntact T J A := Subset.trans hi keep
  have full : Residual.FullAt R.graph (q.indexed T) J u := by
    refine ⟨f.sub hu,q.ordinary_degree (mem_filter.mp hj).1 (f.sub hu) ord,?_⟩
    intro v hv
    exact ⟨fun h => q.basis_core hj g.k.base (g.unchanged t keep (smallA hu) ord hv h),
      fun h => q.pole_intact_adj hj f.string ht hu hv (mem_usable.mp h).2⟩
  have pp := (mem_sdiff.mp f.left).1
  obtain ⟨z,act,_⟩ := full.has_other (q.indexed_forest t.acyclic) pp
    (q.pole_intact_adj hj f.string ht hu pp up)
  refine q.options_mem.mpr ⟨pp,ord,z,act,?_⟩
  have con : connectedOn (q.indexed T) A := by
    intro i hi' j hj'
    refine (component_connected f.string i hi' j hj').mono ?_
    intro x y e
    exact ⟨q.pole_intact_adj hj f.string ht e.2.1 (f.sub e.2.2) e.1,e.2⟩
  obtain ⟨w,hw,wr⟩ := f.finish
  have con' := Soft.attach con hw (q.pole_intact_adj hj f.string ht hw
    (mem_sdiff.mp f.right).1 wr).symm
  have region (y) (hy : y ∈ J) (uy : R.graph.Adj u y) (yp : y ≠ p) :
      y ∈ (insert r A).erase u := by
    have h : y ∈ A ∪ {p,r} := by
      refine f.confined_of_reach hu hy uy ?_
      intro no
      simp only [mem_union,mem_insert,mem_singleton,not_or] at no
      exact g.k.outer_bypass (smallA hu) (g.no_exit (smallA hu) ord hy uy)
        (mem_inter.mpr ⟨pk,f.left⟩) (mem_inter.mpr ⟨rk,f.right⟩)
        (mem_erase.mpr ⟨Ne.symm no.2.1,mem_erase.mpr
          ⟨fun e => f.outside f.left (e.symm ▸ hu),pp⟩⟩)
        (mem_erase.mpr ⟨Ne.symm no.2.2,mem_erase.mpr
          ⟨fun e => f.outside f.right (e.symm ▸ hu),(mem_sdiff.mp f.right).1⟩⟩)
    simp only [mem_union,mem_insert,mem_singleton] at h
    exact mem_erase.mpr ⟨uy.ne.symm,mem_insert.mpr (by tauto)⟩
  have ht' := region z (mem_erase.mp act.right.1).2 act.right.2 act.different.symm
  have small : insert r A ⊆ J := insert_subset (mem_sdiff.mp f.right).1 f.sub
  have conn : connectedOn (q.indexed T) ((insert r A).erase u) := by
    refine suppress le_rfl con' ht' ?_
    intro y hy e
    have yp : y ≠ p := by
      intro eq
      subst y
      exact (mem_insert.mp (mem_erase.mp hy).2).elim f.ne (f.outside f.left)
    rw [(act.limited _ (small (mem_erase.mp hy).2) e).resolve_left yp]
  intro y hy uy yp
  exact (conn _ ht' _ (region _ hy uy yp)).mono (remaining_mono _ (erase_subset_erase _ small))


theorem trial (h : q.First H J) (t : Forest T (q.blockEdges J)) (keep : H ⊆ T)
    (hp : p ∈ K ∩ q.terminals J) : ∃ e ∈ H, q.endTrial T J p e := by
  obtain ⟨A,hi,sub⟩ := q.class_has_unbroken g.k.rel h g.k.class_mem
  obtain ⟨hA,intact⟩ := q.unbroken_mem.mp hi
  obtain ⟨u,hu,up⟩ := g.k.hits hA sub hp
  obtain ⟨r,f⟩ := arm_of_end g.k.rel hA (mem_inter.mp hp).2 hu up
  obtain ⟨v,hv,vr⟩ := f.finish
  have rk := g.k.adj_in (sub hv) (mem_sdiff.mp f.right).1 (.inl (f.ordinary hv)) vr
  have test := g.tested t keep sub (mem_inter.mp hp).1 rk f intact hu up
  have adj := q.pole_intact_adj g.k.rel.1 hA intact hu (mem_sdiff.mp f.left).1 up
  obtain ⟨e,he,eq⟩ := OnTree.realizes adj
  exact ⟨e,he,keep he,u,test,eq⟩

end SixBlock
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.SixBlock.trial
