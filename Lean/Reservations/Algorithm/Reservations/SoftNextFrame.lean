import Reservations.SoftNextFive

/-! # The two nontrivial components in the five-terminal remainder -/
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

structure FiveBlock (q : Schedule R R.children) (H T : Labels q.final.card)
    (J : Finset (Piece n)) (X : Piece n) : Prop where
  rel : q.relevant J
  hh : q.First H J
  t : Forest T (q.blockEdges J)
  keep : H ⊆ T
  iso : q.isolates J = {X}
  five : (q.terminals J).card = 5
  two : (q.heavyClasses H J).card = 2
  zero : q.cycles J = 0
  marks : 2 ≤ (q.marked J).card
  exact_cost : (H \ q.trialEdges T J).card + (q.terminalContacts H T J).card = 6
  contacts : (q.terminalContacts H T J).card = 0 ∨
    (q.terminalContacts H T J).card = 1 ∧ (q.marked J).card = 4

variable {X : Piece n}
namespace FiveBlock
variable (g : q.FiveBlock H T J X)
include g

theorem one : (q.isolates J).card = 1 := by rw [g.iso,card_singleton]
theorem isolated : X ∈ q.isolates J := by rw [g.iso];simp
theorem xt : X ∈ q.terminals J := (mem_filter.mp g.isolated).1
theorem xj : X ∈ J := (mem_sdiff.mp g.xt).1

theorem class_of (hu : u ∈ J) (ne : u ≠ X) :
    cluster (q.indexed H) J u ∈ q.heavyClasses H J :=
  cluster_is_heavy g.rel.1 g.hh.1 hu (by simpa only [g.iso,mem_singleton] using ne)

theorem xout (hk : K ∈ q.heavyClasses H J) : X ∉ K :=
  fun xk => q.heavy_terminal_not_isolate g.rel.1 g.hh.1 hk xk g.xt g.isolated

theorem local_pair (hk : K ∈ q.heavyClasses H J) : q.LocalPair H J K :=
  all_pairs_of_tight g.rel g.hh.1 (by rw [g.five,g.one,g.two]) (by rw [g.five]; decide) hk

theorem no_x (ho : u ∈ q.ordinary) : u ≠ X :=
  fun e => (mem_sdiff.mp g.xt).2 (e ▸ ho)

theorem other_class (hk : K ∈ q.heavyClasses H J) :
    ∃ M, K ≠ M ∧ M ∈ q.heavyClasses H J ∧ q.heavyClasses H J = {K,M} := by
  obtain ⟨k,m,ne,eq⟩ := card_eq_two.mp g.two
  rw [eq,mem_insert,mem_singleton] at hk
  rw [eq]
  rcases hk with rfl|rfl
  · exact ⟨m,ne,mem_insert_of_mem (mem_singleton_self _),rfl⟩
  exact ⟨k,ne.symm,mem_insert_self _ _,pair_comm ..⟩

theorem partition (eq : q.heavyClasses H J = {K,M}) (hu : u ∈ J) (ne : u ≠ X) :
    u ∈ K ∨ u ∈ M := by
  have hm := g.class_of hu ne
  rw [eq,mem_insert,mem_singleton] at hm
  rcases hm with e|e
  · exact .inl (by rw [←e];exact cluster_self _ hu)
  exact .inr (by rw [←e];exact cluster_self _ hu)

theorem single_string (hk : K ∈ q.heavyClasses H J) : (q.inClassStrings J K).card = 1 := by
  obtain ⟨M,ne,hm,_⟩ := g.other_class hk
  obtain ⟨A,hA,sA⟩ := q.class_has_unbroken g.rel g.hh hk
  obtain ⟨D,hD,sD⟩ := q.class_has_unbroken g.rel g.hh hm
  have hd := (q.unbroken_mem.mp hD).1
  have mem : A ∈ q.inClassStrings J K := mem_filter.mpr ⟨(q.unbroken_mem.mp hA).1,sA⟩
  have sub : q.inClassStrings J K ⊆ (q.strings J).erase D := by
    intro L hL
    obtain ⟨hl,sl⟩ := mem_filter.mp hL
    refine mem_erase.mpr ⟨fun e => ?_,hl⟩
    subst L
    obtain ⟨u,hu⟩ := component_nonempty hd
    exact disjoint_left.mp (distinct_classes (g.local_pair hk).comp (g.local_pair hm).comp ne)
      (sl hu) (sD hu)
  have := card_le_card sub
  rw [card_erase_of_mem hd] at this
  have := card_pos.mpr (show (q.inClassStrings J K).Nonempty from ⟨_,mem⟩)
  have := q.rank_excess g.rel g.hh.1 g.t g.keep
  have := q.completion_count g.rel.1 g.hh.1 g.t g.keep
  have := g.zero
  have := g.one
  have := g.two
  have := g.five
  omega

theorem direct_count (hp : p ∈ q.terminals J) (ne : p ≠ X) :
    (q.directList J p).card + 1 = (usable R.graph J p).card := by
  have pj := (mem_sdiff.mp hp).1
  have hk := g.class_of pj ne
  rw [←g.single_string hk]
  exact (g.local_pair hk).incidence_eq (mem_inter.mpr ⟨cluster_self _ pj,hp⟩)

theorem xdirect : q.directList J X = usable R.graph J X :=
  inter_eq_left.mpr fun _ hu => mem_sdiff.mpr
    ⟨(mem_usable.mp hu).1,disjoint_left.mp (mem_filter.mp g.isolated).2 hu⟩

end FiveBlock
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.FiveBlock.direct_count
