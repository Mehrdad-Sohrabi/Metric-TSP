import Reservations.SoftNextSimple

/-! # Direct neighbors and string multiplicity inside a pair component -/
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

def inClassStrings (q : Schedule R R.children) (J K : Finset (Piece n)) :=
  (q.strings J).filter fun A => A ⊆ K

def directList (q : Schedule R R.children) (J : Finset (Piece n)) (p : Piece n) :=
  usable R.graph J p ∩ q.terminals J

namespace LocalPair
variable (g : q.LocalPair H J K)
include g

theorem outer_end : (q.terminals J \ K).Nonempty := by
  have := card_sdiff_add_card_inter (q.terminals J) K
  rw [inter_comm,g.two] at this
  have := g.many
  exact card_pos.mp (by omega)

theorem no_direct_pair (hp : p ∈ K ∩ q.terminals J) (hr : r ∈ K ∩ q.terminals J) :
    r ∉ usable R.graph J p := by
  intro he
  obtain ⟨_,adj,con⟩ := mem_usable.mp he
  obtain ⟨w,hw⟩ := g.outer_end
  obtain ⟨hw,wk⟩ := mem_sdiff.mp hw
  have wj := (mem_sdiff.mp hw).1
  let L := (J.erase p).erase r
  have sub : K \ q.terminals J ⊂ L := by
    refine ⟨fun x h => ?_,fun hn => wk (mem_sdiff.mp (hn ?_)).1⟩
    · obtain ⟨hx,ht⟩ := mem_sdiff.mp h
      exact mem_erase.mpr ⟨fun eq => ht (eq.symm ▸ (mem_inter.mp hr).2),mem_erase.mpr
        ⟨fun eq => ht (eq.symm ▸ (mem_inter.mp hp).2),component_sub g.comp hx⟩⟩
    exact mem_erase.mpr ⟨fun eq => wk (eq.symm ▸ (mem_inter.mp hr).1),mem_erase.mpr
      ⟨fun eq => wk (eq.symm ▸ (mem_inter.mp hp).1),wj⟩⟩
  obtain ⟨u,hu,v,hv,edge,nv⟩ := cross_of_connected con sub (mem_selected.mp g.class_mem).2
  obtain ⟨hu,ho⟩ := mem_sdiff.mp hu
  obtain ⟨vr,hv⟩ := mem_erase.mp hv
  obtain ⟨vp,hv⟩ := mem_erase.mp hv
  have ord : u ∈ q.ordinary := by_contra fun no => ho (mem_sdiff.mpr ⟨component_sub g.comp hu,no⟩)
  have vk : v ∉ K := fun h => vr (g.distinct hp (mem_inter.mpr ⟨h,
    by_contra fun no => nv (mem_sdiff.mpr ⟨h,no⟩)⟩) hr vp adj.ne.symm)
  apply g.chord_split hu ord hv vk edge hp hr adj.ne
  exact Adj.reachable ⟨adj,mem_erase.mpr ⟨vp.symm,mem_erase.mpr
    ⟨fun e => ho (e ▸ (mem_inter.mp hp).2),(mem_sdiff.mp (mem_inter.mp hp).2).1⟩⟩,
    mem_erase.mpr ⟨vr.symm,mem_erase.mpr ⟨fun e => ho (e ▸ (mem_inter.mp hr).2),
      (mem_sdiff.mp (mem_inter.mp hr).2).1⟩⟩⟩

theorem direct_out (hp : p ∈ K ∩ q.terminals J) :
    q.directList J p ⊆ q.terminals J \ K := fun _ h => mem_sdiff.mpr
  ⟨(mem_inter.mp h).2,fun hv =>
    g.no_direct_pair hp (mem_inter.mpr ⟨hv,(mem_inter.mp h).2⟩) (mem_inter.mp h).1⟩

theorem direct_pos (hp : p ∈ K ∩ q.terminals J) : 1 ≤ (q.directList J p).card := by
  obtain ⟨w,hw⟩ := g.outer_end
  obtain ⟨hw,wk⟩ := mem_sdiff.mp hw
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < ((K ∩ q.terminals J).erase p).card by
    rw [card_erase_of_mem hp,g.two];decide)
  obtain ⟨ne,hr⟩ := mem_erase.mp hr
  have rK := (mem_inter.mp hr).1
  have sub : K.erase r ⊂ J.erase r :=
    ⟨erase_subset_erase _ (component_sub g.comp),fun he => wk (mem_erase.mp (he
      (show w ∈ J.erase r from mem_erase.mpr ⟨fun eq => wk (eq.symm ▸ rK),(mem_sdiff.mp hw).1⟩))).2⟩
  obtain ⟨u,hu,v,hv,E,nv⟩ := cross_of_connected
    ((mem_filter.mp g.rel.1).2.core_biconnected.erase r (component_sub g.comp rK))
    sub ⟨_,mem_erase.mpr ⟨ne.symm,(mem_inter.mp hp).1⟩⟩
  obtain ⟨ur,hu⟩ := mem_erase.mp hu
  obtain ⟨vr,hv⟩ := mem_erase.mp hv
  have nt (h : u ∈ q.ordinary ∨ v ∈ q.ordinary) : False :=
    nv (mem_erase.mpr ⟨vr,g.adj_in hu hv h E⟩)
  have up := g.distinct hr
    (mem_inter.mpr ⟨hu,mem_sdiff.mpr ⟨component_sub g.comp hu,fun e => nt (.inl e)⟩⟩) hp ur ne.symm
  subst u
  exact card_pos.mpr ⟨v,mem_inter.mpr ⟨mem_usable.mpr ⟨hv,E⟩,mem_sdiff.mpr ⟨hv,fun e => nt (.inr e)⟩⟩⟩

theorem incidence_eq (hp : p ∈ K ∩ q.terminals J) :
    (q.directList J p).card + (q.inClassStrings J K).card = (usable R.graph J p).card := by
  let M := usable R.graph J p \ q.terminals J
  have f (x) (hx : x ∈ M) :
      x ∈ J ∩ q.ordinary ∧ x ∈ K ∧ (core R.graph J).Adj x p := by
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    obtain ⟨hj,he⟩ := mem_usable.mp hx
    have ho : x ∈ q.ordinary := by_contra fun n => hn (mem_sdiff.mpr ⟨hj,n⟩)
    exact ⟨mem_inter.mpr ⟨hj,ho⟩,g.adj_in (mem_inter.mp hp).1 hj (.inr ho) he,(show (core R.graph J).Adj p x from he).symm⟩
  let C := cluster (core R.graph J) (J ∩ q.ordinary)
  have eq : M.card = (q.inClassStrings J K).card := by
    refine card_bij (fun x _ => C x) ?_ ?_ ?_
    · intro x hx
      have ha : C x ∈ q.strings J := mem_image_of_mem _ (f x hx).1
      exact mem_filter.mpr ⟨ha,q.string_in_class g.rel.1 g.base ha g.class_mem
        (cluster_self _ (f x hx).1) (f x hx).2.1⟩
    · intro x hx y hy e
      change C x = C y at e
      have ha : C x ∈ q.strings J := mem_image_of_mem _ (f x hx).1
      have hY : y ∈ C x := by rw [e]; exact cluster_self _ (f y hy).1
      exact g.unique_end ha (directed_mem.mpr ⟨cluster_self _ (f x hx).1,
        (mem_inter.mp hp).2,(f x hx).2.2⟩)
        (directed_mem.mpr ⟨hY,(mem_inter.mp hp).2,(f y hy).2.2⟩)
    intro A hA
    obtain ⟨hA,hK⟩ := mem_filter.mp hA
    obtain ⟨x,hx,E⟩ := g.hits hA hK hp
    have h := mem_inter.mp (component_sub hA hx)
    exact ⟨x,mem_sdiff.mpr ⟨mem_usable.mpr ⟨h.1,E.symm⟩,fun ht => (mem_sdiff.mp ht).2 h.2⟩,
      (component_eq hA hx).symm⟩
  rw [←eq,add_comm]
  exact card_sdiff_add_card_inter _ _

end LocalPair
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.LocalPair.incidence_eq
#print axioms Reservations.Bands.Region.Schedule.LocalPair.direct_pos
