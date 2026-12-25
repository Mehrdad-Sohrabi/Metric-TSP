import Reservations.PathTodayClassCount
import Reservations.PathTodayCycleCharge
import Reservations.PathBaseExchange

/-!
# §6.7. Which strings meet the selected circuit?

Restricting a heavy basis to the circuit gives a basis of the circuit.
The rank equality also implies that every omitted link is in the
circuit. Thus every skipped string is a circuit string. If the rank
excess is positive there is an intact circuit string as well.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Exposure
set_option maxHeartbeats 3600000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J A K : Finset (Piece n)}
  {U V W X Y Z : Piece n} {H T : Labels q.final.card}

namespace CycleSet
variable (C : q.CycleSet J)

def liveStrings (H : Labels q.final.card) :=
  (q.unbroken H J).filter fun A => (A ∩ C.interior).Nonempty

theorem restriction (hj : q.relevant J) (hh : Forest H (q.heavyPool J)) :
    Forest (H ∩ C.pool) C.pool ∧ C.pool \ H = q.heavyPool J \ H := by
  have hf := C.in_region.trans q.F_sub
  obtain ⟨B,hB,hk⟩ := Paths.Graphic.extend hf
    (show H ∩ C.pool ⊆ C.pool from inter_subset_right)
    (isAcyclic_of_subset inter_subset_left hh.acyclic)
  have hb := card_le_card hk
  have hB' := hB.equal_card C.basis hf
  have hs := sdiff_subset_sdiff C.sub (Subset.rfl : H ⊆ H)
  have hn := card_le_card hs
  have h₁ := C.captures hj
  have h₂ := q.cycles_eq hj hh
  have h₃ := card_sdiff_add_card_eq_card hh.sub
  have h₄ := card_sdiff_add_card_inter C.pool H
  rw [inter_comm] at h₄
  exact ⟨(eq_of_subset_of_card_le hk (by omega)).symm ▸ hB,
    eq_of_subset_of_card_le hs (by omega)⟩

theorem dormant (hj : q.relevant J) (hh : Forest H (q.heavyPool J))
    (t : Forest T (q.blockEdges J)) (hk : H ⊆ T) (ha : A ∈ q.strings J)
    (hu : U ∈ A) (hv : q.valence H U < q.valence T U) :
    A ∈ q.unbroken H J \ C.liveStrings H := by
  have hn : ¬ (A ∩ C.interior).Nonempty := by
    rintro ⟨V,hV⟩
    have hu' := C.whole_string ha (mem_inter.mp hV).1 (mem_inter.mp hV).2 hu
    exact hv.not_ge (no_new_contact hj.1 hh t hk C.sub C.solid
      (mem_inter.mp hu').1 (mem_inter.mp hu').2)
  refine mem_sdiff.mpr ⟨q.unbroken_mem.mpr ⟨ha,fun e he => ?_⟩,
    fun h => hn (mem_filter.mp h).2⟩
  by_contra he'
  have hem : e ∈ C.pool \ H := by
    rw [(C.restriction hj hh).2]
    exact mem_sdiff.mpr ⟨(mem_filter.mp he).1,he'⟩
  obtain ⟨_,i,hi,ha'⟩ := mem_filter.mp he
  obtain ⟨j,rfl⟩ := Sym2.mem_iff_exists.mp hi
  have hin := (q.vertices_of_adj C.in_block (q.adj_of_mem C.in_region (mem_sdiff.mp hem).1)).1
  exact hn ⟨q.U i,mem_inter.mpr ⟨ha',mem_inter.mpr ⟨hin,(mem_inter.mp (component_sub ha ha')).2⟩⟩⟩

theorem restricted_join (hj : q.relevant J) (hh : Forest H (q.heavyPool J))
    (hu : U ∈ C.interior) (hv : V ∈ J) (he : (core R.graph J).Adj U V) :
    (remaining (q.indexed (H ∩ C.pool)) J).Reachable U V := by
  have hU : V ∈ J.filter ((q.indexed C.pool).Adj U) := by
    rw [C.full hu]
    exact mem_usable.mpr ⟨hv,he⟩
  obtain ⟨i,j,rfl,rfl,ha⟩ := (mem_filter.mp hU).2
  apply q.block_reach (inter_subset_right.trans C.in_block)
  rw [(C.restriction hj hh).1.reach]
  exact ha.reachable

theorem live_exists (hj : q.relevant J) (h : q.First H J) (hz : 1 ≤ q.cycles J) :
    (C.liveStrings H).Nonempty := by
  have hC := C.captures hj
  have hn : C.pool.Nonempty := card_pos.mp (by omega)
  obtain ⟨P,hP⟩ := q.solid_meets hj.1 C.sub C.solid hn (q.terminal_present hj)
  obtain ⟨hP,hP'⟩ := mem_inter.mp hP
  obtain ⟨hp,U,hU⟩ := mem_filter.mp hP
  have ht : U ∈ C.interior := by
    have hw := (q.vertices_of_adj C.in_block hU).2
    have hpool := q.indexed_mono C.sub hU
    obtain ⟨i,j,rfl,rfl,ha⟩ := hpool
    have ho := (q.pool_core hj.1 (edgeGraph_adj.mp ha).1 ha.ne).2.resolve_left
      (mem_sdiff.mp hP').2
    exact mem_inter.mpr ⟨hw,ho⟩
  let B := cluster (core R.graph J) (J ∩ q.ordinary) U
  have hb : B ∈ q.strings J := mem_image_of_mem _ (C.in_subset ht)
  have hut : U ∈ B := cluster_self _ (C.in_subset ht)
  have hs := C.whole_string hb hut ht
  obtain ⟨p,r,hne,he⟩ := q.string_ends hj.1 (q.rim_two hj) hb
  have hp₀ : p ∈ q.ends J B := he.symm ▸ mem_insert_self _ _
  have hr₀ : r ∈ q.ends J B := he.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  obtain ⟨hp₁,hp₂,hp₃⟩ := directed_mem.mp hp₀
  obtain ⟨hr₁,hr₂,hr₃⟩ := directed_mem.mp hr₀
  have hjoin := C.restricted_join hj h.1 (hs hp₁) (mem_sdiff.mp hp₂).1 hp₃
  have hjoin' := C.restricted_join hj h.1 (hs hr₁) (mem_sdiff.mp hr₂).1 hr₃
  have hmid : (remaining (q.indexed (H ∩ C.pool)) J).Reachable p.1 r.1 := by
    refine propagate_reachable (component_connected hb _ hp₁ _ hr₁)
      (fun W => (remaining (q.indexed (H ∩ C.pool)) J).Reachable p.1 W) (.refl _) ?_
    intro X Y ih hxy
    exact ih.trans (C.restricted_join hj h.1 (hs hxy.2.1)
      (mem_inter.mp (component_sub hb hxy.2.2)).1 hxy.1)
  have hr := hjoin.symm.trans (hmid.trans hjoin')
  by_contra hf
  let Q := fun W => W = p.2 ∨ ∃ A ∈ q.strings J, W ∈ A ∧
    ∃ X ∈ A, (q.indexed H).Adj X p.2 ∧ X ∈ C.interior
  have h₀ : Q r.2 := by
    refine propagate_reachable hr Q (.inl rfl) ?_
    intro W X hW e
    have hx := e.2.2
    have hxw := q.indexed_mono (show H ∩ C.pool ⊆ H from inter_subset_left) e.1
    rcases hW with eq|⟨A,ha,hw,Y,hy,hyv,hyc⟩
    · subst W
      have ho := (q.basis_touches h.1 hxw).resolve_left (mem_sdiff.mp hp₂).2
      have ht : X ∈ J ∩ q.ordinary := mem_inter.mpr ⟨hx,ho⟩
      have he' := q.indexed_mono (show H ∩ C.pool ⊆ C.pool from inter_subset_right) e.1
      have hin := (q.vertices_of_adj C.in_block he').2
      exact .inr ⟨_,mem_image_of_mem _ ht,cluster_self _ ht,X,cluster_self _ ht,hxw.symm,
        mem_inter.mpr ⟨hin,ho⟩⟩
    by_cases ho : X ∈ q.ordinary
    · exact .inr ⟨A,ha,component_adj ha hw (mem_inter.mpr ⟨hx,ho⟩)
        (mem_usable.mp (q.basis_core hj.1 h.1 hxw)).2,Y,hy,hyv,hyc⟩
    refine .inl (by_contra fun he => ?_)
    exact hf ⟨A,mem_filter.mpr ⟨q.unbroken_of_distinct hj h ha hy hw hp₂
      (mem_sdiff.mpr ⟨hx,ho⟩) hyv hxw (Ne.symm he),Y,mem_inter.mpr ⟨hy,hyc⟩⟩⟩
  rcases h₀ with he|⟨A,ha,hA,_⟩
  · exact hne he.symm
  exact (mem_sdiff.mp hr₂).2 (mem_inter.mp (component_sub ha hA)).2

end CycleSet
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.CycleSet.live_exists
#print axioms Reservations.Bands.Region.Schedule.CycleSet.dormant
