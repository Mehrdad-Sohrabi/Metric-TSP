import Reservations.PathTriadSingle

/-!
# The unique attachment on a single string
Every failed prescription is incident to this attachment. With two
failures the attachment is ordinary and all of its heavy edges fail.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 3200000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J A : Finset (Piece n)} {U V W X Y Z : Piece n}
  {H T : Labels q.final.card} {S : q.PriceSeed} {B : q.BlockTrees} {e : Label q.final.card}

structure SingleLink (q : Schedule R R.children) (H T : Labels q.final.card)
    (J : Finset (Piece n)) (U W : Piece n) : Prop where
  triad : q.Triad J
  single : (q.strings J).card = 1
  base : Forest H (q.heavyPool J)
  tree : Forest T (q.blockEdges J)
  keeps : H ⊆ T
  hu : U ∈ J
  iso : W ∈ q.isolates J
  link : ∃ e, (T \ H) = {e} ∧ Sym2.map q.U e = s(U,W)

theorem Triad.attach (g : q.Triad J) (hs : (q.strings J).card = 1)
    (hh : Forest H (q.heavyPool J)) (t : Forest T (q.blockEdges J)) (hk : H ⊆ T) :
    ∃ U W, q.SingleLink H T J U W := by
  obtain ⟨W,hw⟩ := card_pos.mp (show 0 < (q.isolates J).card by rw [g.one];decide)
  have hm := (mem_sdiff.mp (mem_filter.mp hw).1).1
  obtain ⟨e,he⟩ := card_pos.mp (q.tree_positive g.rel.1 t hm)
  obtain ⟨U,hu,_,heq⟩ := q.linksAt_other t.sub he
  have hn : e ∉ H := by
    intro hin
    obtain ⟨V,_,ha,_⟩ := q.linksAt_other (hh.sub.trans inter_subset_right)
      (show e ∈ q.linksAt H W from mem_filter.mpr ⟨hin,(mem_filter.mp he).2⟩)
    exact q.isolate_no_heavy g.rel.1 hh hw ha
  have he' : e ∈ T \ H := mem_sdiff.mpr ⟨(mem_filter.mp he).1,hn⟩
  have hs' := eq_of_subset_of_card_le (singleton_subset_iff.mpr he') (by
    rw [card_singleton,g.extensions hh t hk])
  exact ⟨U,W,g,hs,hh,t,hk,hu,hw,e,hs'.symm,heq.trans Sym2.eq_swap⟩

namespace SingleLink
variable (L : q.SingleLink H T J U W)
include L

theorem ordinary_string : J ∩ q.ordinary ∈ q.strings J := by
  obtain ⟨A,ha⟩ := card_eq_one.mp L.single
  have he : (q.strings J).biUnion id = J ∩ q.ordinary := clusters_biUnion ..
  rw [ha,singleton_biUnion] at he
  rw [← he]
  exact ha.symm ▸ mem_singleton_self _

theorem terminal_degree (hv : V ∈ q.terminals J) : q.valence H V ≤ 1 := by
  rw [q.neighbor_valence (L.base.sub.trans inter_subset_right)]
  refine card_le_one.mpr fun Y hy Z hz => ?_
  have step (X) (hx : X ∈ J.filter ((q.indexed H).Adj V)) :
      (X,V) ∈ q.ends J (J ∩ q.ordinary) := by
    obtain ⟨hx,ha⟩ := mem_filter.mp hx
    have ho := (q.basis_touches L.base ha).resolve_left (mem_sdiff.mp hv).2
    exact directed_mem.mpr ⟨mem_inter.mpr ⟨hx,ho⟩,hv,
      (mem_usable.mp (q.basis_core L.triad.rel.1 L.base ha.symm)).2⟩
  exact L.triad.unique_end L.ordinary_string (step _ hy) (step _ hz)

theorem link_cap {B : q.BlockTrees} (h : H = B.heavy J) :
    min (1:ℝ) (pairSum x U W) ≤ B.completionCap J := by
  obtain ⟨e,he,hm⟩ := L.link
  have hb := (mem_filter.mp L.triad.rel.1).1
  have hk := L.keeps
  rw [h] at hk he
  have hc := (B.best J hb).best _ L.tree hk
  rw [he,sum_singleton,cap,q.oriented_mass hm] at hc
  exact hc

theorem no_extra (hu : V ≠ U) (hw : V ≠ W) : q.valence T V ≤ q.valence H V := by
  refine card_le_card fun e he => ?_
  obtain ⟨he,hm⟩ := mem_filter.mp he
  refine mem_filter.mpr ⟨?_,hm⟩
  by_contra hn
  obtain ⟨f,hf,h⟩ := L.link
  have eq : e = f := mem_singleton.mp (hf ▸ mem_sdiff.mpr ⟨he,hn⟩)
  rw [eq,h,Sym2.mem_iff] at hm
  exact hm.elim hu hw

theorem only_flag (hv : V ∈ J) (he : e ∈ q.flags H T V) : V = U := by
  rw [flags] at he
  split at he
  next h =>
    by_contra hu
    have hw : V ≠ W := by
      intro eq
      subst V
      obtain ⟨Y,_,ha,_⟩ := q.linksAt_other (L.base.sub.trans inter_subset_right) he
      exact q.isolate_no_heavy L.triad.rel.1 L.base L.iso ha
    have hlt := L.no_extra hu hw
    rcases h with ⟨h₁,h₂|h₂⟩
    · exact (by have := L.terminal_degree (mem_sdiff.mpr ⟨hv,h₂⟩); omega)
    exact h₂.not_ge hlt
  exact (notMem_empty _ he).elim

theorem failures_sub : H \ q.trialEdges T J ⊆ q.linksAt H U := by
  intro e he
  obtain ⟨V,hv,hf⟩ := mem_biUnion.mp (q.missed_flags L.triad.rel.1 L.base L.tree L.keeps he)
  rw [← L.only_flag hv hf]
  rw [flags] at hf
  split at hf
  · exact hf
  exact (notMem_empty _ hf).elim

theorem double (hd : 2 ≤ (H \ q.trialEdges T J).card) :
    U ∈ J ∩ q.ordinary ∧ H \ q.trialEdges T J = q.linksAt H U := by
  have hh : 2 ≤ q.valence H U := hd.trans (card_le_card L.failures_sub)
  have ho : U ∈ q.ordinary := by
    by_contra h
    have := L.terminal_degree (mem_sdiff.mpr ⟨L.hu,h⟩)
    omega
  exact ⟨mem_inter.mpr ⟨L.hu,ho⟩,eq_of_subset_of_card_le L.failures_sub
    ((q.ordinary_small L.triad.rel.1 L.base L.hu ho).trans hd)⟩

theorem full_basis : H = q.heavyPool J := by
  have h := q.cycles_eq L.triad.rel L.base
  rw [L.triad.single_count L.single,zero_add] at h
  exact eq_of_subset_of_card_le L.base.sub h.ge

end SingleLink
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.SingleLink.double
