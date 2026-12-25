import Reservations.SoftNextSixTest

/-! # A successful test at the unique terminal contact leaves one spare allowance -/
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

theorem documented_bound {D : Finset (Piece n)} (hj : J ∈ q.cyclic) (sub : D ⊆ q.terminals J)
    (doc : ∀ p ∈ D, ∃ e ∈ H, q.endTrial T J p e) :
    (H \ q.trialEdges T J).card + D.card ≤ (q.denseEdges H T J).card := by
  obtain ⟨i,hi⟩ := q.blocks.nonempty (mem_filter.mp hj).1
  obtain ⟨j,_⟩ := q.U_onto (q.blocks.sub _ (mem_filter.mp hj).1 hi)
  have : Nonempty (Label q.final.card) := ⟨s(j,j)⟩
  choose! pick paid using doc
  have inj : Set.InjOn pick D := by
    intro p hp v hv eq
    have he := (paid v hv).2
    rw [← eq] at he
    exact (paid _ hp).2.unique he (sub hp)
  have note (e) (he : e ∈ D.image pick) : e ∈ q.denseEdges H T J ∧ e ∈ q.trialEdges T J := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    have ha := (paid _ hp).2.mem (sub hp)
    exact ⟨mem_filter.mpr ⟨(paid _ hp).1,.inl (mem_sdiff.mp (mem_inter.mp ha).1).2⟩,
      (mem_inter.mp ha).2⟩
  have hd : Disjoint (H \ q.trialEdges T J) (D.image pick) :=
    disjoint_left.mpr fun e he hm => (mem_sdiff.mp he).2 (note _ hm).2
  have hs : (H \ q.trialEdges T J) ∪ D.image pick ⊆ q.denseEdges H T J :=
    union_subset (fun _ he => mem_filter.mpr ⟨(mem_sdiff.mp he).1,.inr (mem_sdiff.mp he).2⟩)
      (fun _ he => (note _ he).1)
  have h := card_le_card hs
  rwa [card_union_of_disjoint hd,card_image_of_injOn inj] at h


variable {X : Piece n}
namespace SixBlock
variable (g : q.SixBlock H J K M X)
include g

theorem contact (t : Forest T (q.blockEdges J)) (keep : H ⊆ T) :
    (K ∩ q.terminalContacts H T J).Nonempty := by
  have two : 2 ≤ (q.heavyClasses H J).card + (q.isolates J).card := by
    rw [g.eq,card_pair g.ne];omega
  obtain ⟨u,hu,pos,larger⟩ := q.class_exit g.k.rel g.k.base t keep two g.k.class_mem
  refine ⟨u,mem_inter.mpr ⟨hu,mem_filter.mpr
    ⟨mem_sdiff.mpr ⟨component_sub g.k.comp hu,?_⟩,pos,larger⟩⟩⟩
  intro ho
  apply larger.not_ge
  rw [q.neighbor_valence t.sub,q.neighbor_valence (g.k.base.sub.trans inter_subset_right)]
  exact card_le_card fun _ h =>
    mem_filter.mpr ⟨(mem_filter.mp h).1,g.unchanged t keep hu ho
      (mem_filter.mp h).1 (mem_filter.mp h).2⟩

theorem strict (h : q.First H J) (t : Forest T (q.blockEdges J)) (keep : H ⊆ T)
    (one : (q.terminalContacts H T J).card ≤ 1) :
    (H \ q.trialEdges T J).card + (q.innerMiss H T J).card +
      (q.terminalContacts H T J).card + 8 ≤ (q.denseEdges H T J).card + 4*(T \ H).card := by
  let D := q.terminals J \ q.isolates J
  let C := D.filter (fun p => q.clearAt H T J p ∨ p ∈ K)
  let V := D \ C
  have sc : C ⊆ D := filter_subset _ _
  have sv : V ⊆ D := sdiff_subset
  have sd : D ⊆ q.terminals J := sdiff_subset
  have doc (p) (hp : p ∈ C) : ∃ e ∈ H, q.endTrial T J p e := by
    have pt := sd (sc hp)
    rcases (mem_filter.mp hp).2 with clean|pk
    · exact terminal_trial g.k.rel.1 g.k.base t (q.relevant_two g.k.rel) pt
        (mem_filter.mp (g.mark pt)).2.2.2.1.ge clean
    exact g.trial h t keep (mem_inter.mpr ⟨pk,pt⟩)
  obtain ⟨r,hr⟩ := g.contact t keep
  obtain ⟨rk,rc⟩ := mem_inter.mp hr
  have positive := card_pos.mpr (show (q.terminalContacts H T J).Nonempty from ⟨r,rc⟩)
  have low (p) (hp : p ∈ V) : q.valence T p ≤ q.valence H p := by
    by_contra! more
    have pt := sd (sv hp)
    have pc : p ∈ q.terminalContacts H T J := mem_filter.mpr
      ⟨pt,positive_off_isolate g.k.rel g.k.base (mem_sdiff.mp pt).1 (mem_sdiff.mp (sv hp)).2,more⟩
    have eq := card_le_one.mp one _ pc _ rc
    exact (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨sv hp,.inr (eq.symm ▸ rk)⟩)
  have a := documented_bound g.k.rel.1 (sc.trans sd) doc
  have b := count_ordinary_flags g.k.rel.1 g.k.base t keep (sv.trans sd)
    (fun p hp test => (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨sv hp,.inl test⟩)) low
  have c := flags_with_contacts g.k.rel.1 g.k.base t keep
  have vc : V.card + C.card = D.card := card_sdiff_add_card_eq_card sc
  have di : D.card + (q.isolates J).card = (q.terminals J).card :=
    card_sdiff_add_card_eq_card (filter_subset _ _)
  have iso : (q.isolates J).card = 1 := by rw [g.iso,card_singleton]
  have := g.six
  omega

end SixBlock
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.SixBlock.strict
