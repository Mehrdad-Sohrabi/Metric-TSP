import RecursiveTSP.BlockTypes
import RecursiveTSP.Nonseparating
import RecursiveTSP.AllBlocks
import RecursiveTSP.HallAssignments

/-!
# Selection in one cyclic or bridge block

The Hall requests consist of one per ordinary vertex and one extra
request at a vertex with exactly two neighbors in the original block
when its two terminals are adjacent in the usable graph.
-/
noncomputable section
namespace RecursiveTSP.Price.Grid.Region.Schedule
open TSPGap Finset Classical Exposure

variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ} {d : Grid c x} {R : Region d}
  (q : Schedule R R.children) (D : Decomposition R.graph q.survive)
  {J : Finset (Shore n)}

structure Choices (q : Schedule R R.children) (J : Finset (Shore n))
    (E : Finset (Shore n × Shore n)) : Prop where
  ends : ∀ p ∈ E, p.1 ∈ J ∧ p.2 ∈ J ∧ R.graph.Adj p.1 p.2
  orient : ∀ p ∈ E, p.swap ∉ E
  ordinary : J.card ≠ 2 → ∀ p ∈ E, p.1 ∈ q.ordinary ∧ p.2 ∈ usable R.graph J p.1
  double : J.card ≠ 2 → ∀ U V W, (U,V) ∈ E → (U,W) ∈ E → V ≠ W → q.neighbors U = {V,W}
  count : J.card - 1 ≤ E.card + 2 * ((J \ q.ordinary).card - 2) + if q.short J then 1 else 0

private theorem extra (hb : Biconnected R.graph J) :
    ∃ M : Finset (Shore n), M ⊆ J ∩ q.ordinary ∧ M.card ≤ 1 ∧
      (M.Nonempty → J ∩ q.ordinary ⊂ J) ∧
      (∀ U ∈ M, ∀ V ∈ J, R.graph.Adj U V → V ∈ usable R.graph J U) ∧
      J.card - 1 ≤ (J ∩ q.ordinary).card + M.card +
        2 * ((J \ q.ordinary).card - 2) + if q.short J then 1 else 0 := by
  have hc := card_sdiff_add_card_inter J q.ordinary
  by_cases h : (J \ q.ordinary).card = 2 ∧ ¬q.short J
  · have hn : ∃ a ∈ J \ q.ordinary, ∃ b ∈ J \ q.ordinary, b ∈ usable R.graph J a := by
      by_contra! hz
      exact h.2 ⟨hb.size,h.1,hz⟩
    obtain ⟨a,ha,b,hb',he⟩ := hn
    have hne := (mem_usable.mp he).2.1.ne
    obtain ⟨U,hu,hua,hub,hU⟩ := hb.degree_two (mem_sdiff.mp ha).1 he
    have eq : J \ q.ordinary = {a,b} := by
      refine (eq_of_subset_of_card_le (s := {a,b}) ?_ ?_).symm
      · exact insert_subset ha (singleton_subset_iff.mpr hb')
      rw [h.1,card_pair hne]
    have hO : U ∈ J ∩ q.ordinary := by
      refine mem_inter.mpr ⟨hu,?_⟩
      by_contra hno
      have hm := mem_sdiff.mpr ⟨hu,hno⟩
      rw [eq] at hm
      simp [hua,hub] at hm
    refine ⟨{U},singleton_subset_iff.mpr hO,(card_singleton _).le,
      fun _ => ⟨inter_subset_left,fun hh => (mem_sdiff.mp ha).2
        (mem_inter.mp (hh (mem_sdiff.mp ha).1)).2⟩,?_,?_⟩
    · intro W hw
      rwa [mem_singleton.mp hw]
    rw [card_singleton]
    omega
  refine ⟨∅,empty_subset _,by simp,by simp,by simp,?_⟩
  rw [card_empty]
  split
  · omega
  · rename_i hn
    have hne : (J \ q.ordinary).card ≠ 2 := fun h' => h ⟨h',hn⟩
    omega

private theorem bridge_choice (he : J.card = 2) (hc : connectedOn R.graph J) :
    ∃ E, q.Choices J E := by
  obtain ⟨U,V,hne,rfl⟩ := card_eq_two.mp he
  have hs : ({U} : Finset (Shore n)) ⊂ {U,V} :=
    ⟨by simp,fun h => hne (mem_singleton.mp (h (mem_insert_of_mem (mem_singleton_self V)))).symm⟩
  obtain ⟨a,ha,b,hb,hab,hb'⟩ := cross_of_connected hc hs (singleton_nonempty _)
  refine ⟨{(a,b)},?_,?_,?_,?_,?_⟩
  · intro p hp
    rw [mem_singleton.mp hp]
    exact ⟨hs.1 ha,hb,hab⟩
  · intro p hp hp'
    rw [mem_singleton.mp hp,mem_singleton] at hp'
    exact hab.ne (congrArg Prod.snd hp')
  · exact fun h => (h he).elim
  · exact fun h => (h he).elim
  · rw [he,card_singleton]; omega

theorem choices (hx : x ∈ subtourLP n) (hj : J ∈ D.blocks) :
    ∃ E, q.Choices J E := by
  rcases D.cases J hj with ⟨he,hc⟩ | hb
  · exact q.bridge_choice he hc
  have hd (U) (hu : U ∈ J ∩ q.ordinary) : (usable R.graph J U).card = 2 := by
    obtain ⟨huJ,ho⟩ := mem_inter.mp hu
    obtain ⟨_,he,hl⟩ := q.ordinary_data ho
    exact q.ordinary_degree hx (D.sub J hj) hb huJ (q.ordinary_neighbors D hj huJ ho) he hl
  obtain ⟨M,hs,hm,hp,hfull,hl⟩ := q.extra hb
  obtain ⟨E,hE,hor,hdup,hcard⟩ := hb.assign inter_subset_left hd
    (fun _ => hb.usable_cross) M hs hm hp
  refine ⟨E,?_,hor,?_,?_,by omega⟩
  · intro p he
    obtain ⟨hu,hv⟩ := hE p he
    exact ⟨(mem_inter.mp hu).1,(mem_usable.mp hv).1,(mem_usable.mp hv).2.1⟩
  · exact fun _ p he => ⟨(mem_inter.mp (hE p he).1).2,(hE p he).2⟩
  · intro _ U V W hv hw hne
    have hu := hdup U V W hv hw hne
    obtain ⟨huJ,ho⟩ := mem_inter.mp (hs hu)
    have hpair : ({V,W} : Finset (Shore n)) = usable R.graph J U := by
      refine eq_of_subset_of_card_le
        (insert_subset (hE _ hv).2 (singleton_subset_iff.mpr (hE _ hw).2)) ?_
      rw [hd U (hs hu),card_pair hne]
    rw [hpair]
    refine Subset.antisymm ?_ ?_
    · intro A ha
      exact hfull U hu A (q.ordinary_neighbors D hj huJ ho ha) (q.neighbors_mem ha).2
    · intro A ha
      exact mem_filter.mpr ⟨D.sub J hj (mem_usable.mp ha).1,(mem_usable.mp ha).2.1⟩

end RecursiveTSP.Price.Grid.Region.Schedule
