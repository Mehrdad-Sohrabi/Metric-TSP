import Reservations.PathTodayClassPair
import Reservations.PathTodayPolesBypass

/-!
# §6.7. A second parallel path in a two-terminal component

Solidity supplies a second edge at the first pole. It belongs to a
different string, which necessarily reaches the other pole. Combining
this bypass with the exterior one works after deletion of any other
vertex, provided neither pole was deleted.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.LocalPair
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Exposure
set_option maxHeartbeats 3700000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J A K : Finset (Piece n)}
  {U V W X Y Z S : Piece n} {H T : Labels q.final.card} {C : q.CycleSet J}

variable (g : q.LocalPair H J K)
include g

theorem unique_end (ha : A ∈ q.strings J) (hy : (Y,U) ∈ q.ends J A)
    (hz : (Z,U) ∈ q.ends J A) : Y = Z := by
  obtain ⟨p,r,ne,he⟩ := q.string_ends g.rel.1 (q.rim_two g.rel) ha
  rw [he,mem_insert,mem_singleton] at hy hz
  rcases hy with hy|hy <;> rcases hz with hz|hz
  · exact congrArg Prod.fst (hy.trans hz.symm)
  · exact (ne ((show p.2 = U from (congrArg Prod.snd hy).symm).trans (congrArg Prod.snd hz))).elim
  · exact (ne ((show p.2 = U from (congrArg Prod.snd hz).symm).trans (congrArg Prod.snd hy))).elim
  exact congrArg Prod.fst (hy.trans hz.symm)

theorem alternate_string (hu : U ∈ C.interior) (hv : V ∈ K ∩ q.terminals J)
    (ha : (core R.graph J).Adj U V) :
    ∃ A ∈ q.strings J, A ⊆ K ∧ U ∉ A ∧ ∃ W ∈ A, (core R.graph J).Adj W V := by
  have he : (q.indexed C.pool).Adj V U := by
    have h : V ∈ usable R.graph J U := mem_usable.mpr ⟨component_sub g.comp (mem_inter.mp hv).1,ha⟩
    rw [← C.full hu] at h
    exact (mem_filter.mp h).2.symm
  obtain ⟨i,j,rfl,rfl,he⟩ := he
  obtain ⟨W,hw,hW,ne,_⟩ := q.avoid_label C.in_block C.solid (edgeGraph_adj.mp he).1
  have hn := (mem_sdiff.mp (mem_inter.mp hv).2).2
  have hw' : W ∈ q.ordinary := by
    obtain ⟨a,b,h₁,h₂,h₃⟩ := hW
    have h₄ := q.pool_core g.rel.1 (C.sub (edgeGraph_adj.mp h₃).1) h₃.ne
    rw [h₁,h₂] at h₄
    exact h₄.2.resolve_left hn
  have hW' : (core R.graph J).Adj (q.U i) W := (mem_usable.mp (q.indexed_pool_core g.rel.1 (q.indexed_mono C.sub hW))).2
  have hWJ := (mem_erase.mp hw).2
  have hw₀ : W ∈ J ∩ q.ordinary := mem_inter.mpr ⟨hWJ,hw'⟩
  let A := cluster (core R.graph J) (J ∩ q.ordinary) W
  have hA : A ∈ q.strings J := mem_image_of_mem _ hw₀
  have hWA : W ∈ A := cluster_self _ hw₀
  have hWK := g.adj_in (mem_inter.mp hv).1 hWJ (.inr hw') hW'
  refine ⟨A,hA,q.string_in_class g.rel.1 g.base hA g.class_mem hWA hWK,?_,W,hWA,hW'.symm⟩
  intro huA
  exact ne (g.unique_end hA (directed_mem.mpr ⟨hWA,(mem_inter.mp hv).2,hW'.symm⟩)
    (directed_mem.mpr ⟨huA,(mem_inter.mp hv).2,ha⟩))

theorem bypass (hu : U ∈ C.interior) (huk : U ∈ K)
    (hv : V ∈ K ∩ q.terminals J) (hz : Z ∈ K ∩ q.terminals J)
    (ha : (core R.graph J).Adj U V)
    (hv' : V ∈ (J.erase U).erase X) (hz' : Z ∈ (J.erase U).erase X) :
    (remaining R.graph ((J.erase U).erase X)).Reachable V Z := by
  by_cases hx : X ∈ K
  · exact g.outer_bypass huk hx hv hz hv' hz'
  obtain ⟨A,hA,hK,hU,P,hp,h₁⟩ := g.alternate_string hu hv ha
  obtain ⟨Q,hq,h₂⟩ := g.hits hA hK hz
  have sub : A ⊆ (J.erase U).erase X := fun _ hy =>
    mem_erase.mpr ⟨fun eq => hx (eq ▸ hK hy),mem_erase.mpr ⟨fun eq => hU (eq ▸ hy),
      (mem_inter.mp (component_sub hA hy)).1⟩⟩
  let M := remaining R.graph ((J.erase U).erase X)
  have hp' : M.Adj V P := ⟨h₁.1.symm,hv',sub hp⟩
  have hq' : M.Adj Q Z := ⟨h₂.1,sub hq,hz'⟩
  exact hp'.reachable.trans (((component_connected hA _ hp _ hq).mono
    ((remaining_le core_le A).trans (remaining_mono _ sub))).trans hq'.reachable)

end Reservations.Bands.Region.Schedule.LocalPair
#print axioms Reservations.Bands.Region.Schedule.LocalPair.bypass
