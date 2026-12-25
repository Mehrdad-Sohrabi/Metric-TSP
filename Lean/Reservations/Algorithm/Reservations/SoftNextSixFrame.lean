import Reservations.SoftNextSixMarked

/-! # Pair and three-terminal classes in a six-mark block -/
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

structure SixBlock (q : Schedule R R.children) (H : Labels q.final.card)
    (J K M : Finset (Piece n)) (X : Piece n) : Prop where
  k : q.LocalPair H J K
  m : M ∈ q.heavyClasses H J
  eq : q.heavyClasses H J = {K,M}
  ne : K ≠ M
  iso : q.isolates J = {X}
  six : (q.terminals J).card = 6
  mark : q.terminals J ⊆ q.marked J

variable {X : Piece n}
namespace SixBlock
variable (g : q.SixBlock H J K M X)
include g

theorem mc : M ∈ clusters (q.indexed H) J := (mem_selected.mp g.m).1
theorem dis : Disjoint K M := distinct_classes g.k.comp g.mc g.ne
theorem ix : X ∈ q.isolates J := by rw [g.iso];simp
theorem xt : X ∈ q.terminals J := (mem_filter.mp g.ix).1
theorem xj : X ∈ J := (mem_sdiff.mp g.xt).1
theorem xk : X ∉ K := fun h =>
  q.heavy_terminal_not_isolate g.k.rel.1 g.k.base g.k.class_mem h g.xt g.ix
theorem xm : X ∉ M := fun h =>
  q.heavy_terminal_not_isolate g.k.rel.1 g.k.base g.m h g.xt g.ix

theorem partition (hu : u ∈ J) (ne : u ≠ X) (out : u ∉ K) : u ∈ M := by
  have hc := cluster_is_heavy g.k.rel.1 g.k.base hu
    (by simpa only [g.iso,mem_singleton] using ne)
  rw [g.eq,mem_insert,mem_singleton] at hc
  rcases hc with eq|eq
  · exact (out (by rw [← eq];exact cluster_self _ hu)).elim
  rw [←eq];exact cluster_self _ hu

theorem three : (M ∩ q.terminals J).card = 3 := by
  have eq : M ∩ q.terminals J = (q.terminals J \ K).erase X := by
    ext v
    rw [mem_inter,mem_erase,mem_sdiff]
    exact ⟨fun h => ⟨fun e => g.xm (e ▸ h.1),h.2,fun vk => disjoint_left.mp g.dis vk h.1⟩,
      fun h => ⟨g.partition (mem_sdiff.mp h.2.1).1 h.1 h.2.2,h.2.1⟩⟩
  rw [eq,card_erase_of_mem (mem_sdiff.mpr ⟨g.xt,g.xk⟩)]
  have h := card_sdiff_add_card_inter (q.terminals J) K
  rw [inter_comm,g.k.two,g.six] at h
  omega

theorem chord_degrees (hu : u ∈ K) (ho : u ∈ q.ordinary) (hw : w ∈ J) (wk : w ∉ K)
    (edge : R.graph.Adj u w) (hp : p ∈ K ∩ q.terminals J) :
    (q.directList J p).card = 2 := by
  obtain ⟨a,ha,b,hb,_,no⟩ := g.k.chord_ends hu ho hw wk edge
  let L := (J.erase u).erase w
  have into {y} (hy : y ∈ K ∩ q.terminals J) : y ∈ L :=
    mem_erase.mpr ⟨fun e => wk (e ▸ (mem_inter.mp hy).1),mem_erase.mpr
      ⟨fun e => (mem_sdiff.mp (mem_inter.mp hy).2).2 (e.symm ▸ ho),
       (mem_sdiff.mp (mem_inter.mp hy).2).1⟩⟩
  have all (A) (hA : A ∈ q.inClassStrings J K) : u ∈ A := by
    obtain ⟨hA,sub⟩ := mem_filter.mp hA
    obtain ⟨x,hx,xa⟩ := g.k.hits hA sub ha
    obtain ⟨y,hy,yb⟩ := g.k.hits hA sub hb
    by_contra n
    have s : A ⊆ L := fun _ hv => mem_erase.mpr ⟨fun e => wk (e ▸ sub hv),
      mem_erase.mpr ⟨fun e => n (e ▸ hv),component_sub g.k.comp (sub hv)⟩⟩
    have ax : (remaining R.graph L).Adj a x := ⟨xa.1.symm,into ha,s hx⟩
    have by' : (remaining R.graph L).Adj b y := ⟨yb.1.symm,into hb,s hy⟩
    exact no (ax.reachable.trans (((component_connected hA x hx y hy).mono
      ((remaining_le core_le A).trans (remaining_mono _ s))).trans by'.reachable.symm))
  have le := card_le_one.mpr (show ∀ A ∈ q.inClassStrings J K, ∀ B ∈ q.inClassStrings J K, A=B
    from fun A hA B hB => (component_eq (mem_filter.mp hA).1 (all _ hA)).trans
      (component_eq (mem_filter.mp hB).1 (all _ hB)).symm)
  have uo := mem_inter.mpr ⟨component_sub g.k.comp hu,ho⟩
  have ha : cluster (core R.graph J) (J ∩ q.ordinary) u ∈ q.strings J := mem_image_of_mem _ uo
  have pos := card_pos.mpr (show (q.inClassStrings J K).Nonempty from
    ⟨_,mem_filter.mpr ⟨ha,q.string_in_class g.k.rel.1 g.k.base ha g.k.class_mem
      (cluster_self _ uo) hu⟩⟩)
  have eq := g.k.incidence_eq hp
  rw [(mem_filter.mp (g.mark (mem_inter.mp hp).2)).2.2.2.1] at eq
  omega

end SixBlock
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.SixBlock.chord_degrees
