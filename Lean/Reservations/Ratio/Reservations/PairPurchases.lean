import Reservations.PairComponents

/-!
# The purchases forced by a low link
A nonprincipal component touched by a low link owns a separate low tree
edge. Components are identified by the cuts crossed by these labels.
-/
noncomputable section
namespace Reservations.Bands.Schedules
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price

set_option maxHeartbeats 1150000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  (P : Schedules d hx) {i : Fin P.m} {e : Label n}
  {D E : Finset (Piece n)} {A B : Piece n} {t : ℝ} {T : Labels n}

def extras (T : Labels n) (t : ℝ) (i : Fin P.m) :=
  (P.bought T t i).filter fun e => P.kind e = 2

/-- The nonmate mass billed at one end of the site. -/
def bills (t : ℝ) (i : Fin P.m) (A : Piece n) :=
  P.billing t i ∩ (cutEdges A \ betweenEdges (P.U i) (P.V i))

theorem locate (ha : A ∈ (P.step i).ends) (he : e ∈ P.bills t i A) :
    ∃ D, P.Block i D ∧ e ∈ betweenEdges A (D.biUnion id) := by
  obtain ⟨hb,hsd⟩ := mem_inter.mp he
  obtain ⟨hcut,hnot⟩ := mem_sdiff.mp hsd
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_cutEdges_iff''.mp hcut
  obtain ⟨hm,hs⟩ := mem_filter.mp hb
  have hh := (P.stage_spec hs).1.1
  have hi : s(u,v) ∈ d.F ((P.site i).level+1) :=
    mem_filter.mpr ⟨(mem_filter.mp hm).1,(d.band_eq.mp hh).2⟩
  have hA := (P.avail i).sub (Region.Step.ends_sub (P.avail i) ha)
  have hu' := ((P.site i).mem_children.mp hA).2 hu
  have hn : u ≠ v := fun h => mem_compl.mp hv (h ▸ hu)
  have hv' := (P.site i).upper.absorb hu' (edgeGraph_adj.mpr ⟨hi,hn⟩).reachable
  obtain ⟨B,hB,hv'⟩ := (P.site i).children_cover hv'
  have hAB : A ≠ B := fun h => mem_compl.mp hv (h.symm ▸ hv')
  have hcut' : s(u,v) ∈ cutEdges B := mem_cutEdges_pair.mpr
    (.inr ⟨hv',disjoint_left.mp ((P.site i).children_disjoint hA hB hAB) hu⟩)
  have hLive : B ∈ (P.step i).live := by
    by_contra h
    obtain ⟨j,hj,he,hj'⟩ := P.absent hB h
    have ht : s(u,v) ∈ P.touches j := by
      rw [Region.Step.ends,mem_insert,mem_singleton] at hj'
      rcases hj' with rfl|rfl
      · exact mem_union.mpr (.inl hcut')
      · exact mem_union.mpr (.inr hcut')
    have hc := P.stage_hit (mem_filter.mpr ⟨mem_univ j,
      hh.trans (congrArg (fun R : d.Region => d.s R.level) he.symm),ht⟩)
    omega
  have hB' : B ∉ (P.step i).ends := by
    intro h
    rw [Region.Step.ends,mem_insert,mem_singleton] at ha h
    rcases ha with rfl|rfl <;> rcases h with rfl|rfl
    · exact hAB rfl
    · exact hnot (mem_betweenEdges_pair.mpr (.inl ⟨hu,hv'⟩))
    · exact hnot (mem_betweenEdges_pair.mpr (.inr ⟨hv',hu⟩))
    · exact hAB rfl
  simp only [Region.Step.ends,mem_insert,mem_singleton,not_or] at hB'
  have hr : B ∈ (P.step i).rest :=
    mem_erase.mpr ⟨hB'.2,mem_erase.mpr ⟨hB'.1,hLive⟩⟩
  obtain ⟨D,k,hD⟩ := P.block_of_child hr
  exact ⟨D,k,mem_betweenEdges_pair.mpr (.inl ⟨hu,mem_biUnion.mpr ⟨B,hD,hv'⟩⟩)⟩

variable {P}

theorem Block.purchase (k : P.Block i D) (hT : Greedy P.priorityKey T)
    (hn : D ≠ (P.step i).C) (he : e ∈ P.billing t i) (hc : e ∈ cutEdges (D.biUnion id)) :
    ∃ f ∈ P.extras T t i, f ∈ cutEdges (D.biUnion id) := by
  obtain ⟨hl,hs⟩ := mem_filter.mp he
  have hk := k.last_class hn hs hc
  obtain ⟨g,hg,hg',hg'',hcut,hmin⟩ := P.force_link hT i (D.biUnion id) 2
    ⟨e,hs,hk,hc⟩ (fun _ h => k.isolated h)
    (fun _ hs' hg => (k.last_class hn hs' hg).ge)
  have hlt := (hmin e hs hk hc).trans_lt (mem_filter.mp hl).2
  exact ⟨g,mem_filter.mpr ⟨mem_inter.mpr ⟨hg,mem_filter.mpr
    ⟨mem_filter.mpr ⟨cutEdges_subset_edgeFinset'' _ hcut,hlt⟩,hg'⟩⟩,hg''⟩,hcut⟩

theorem Block.only (k : P.Block i D) (hT : Greedy P.priorityKey T)
    (hn : D ≠ (P.step i).C) (he : e ∈ P.billing t i) (hc : e ∈ cutEdges (D.biUnion id))
    (hm : (P.extras T t i).card ≤ 1) (ha : A ∈ (P.step i).ends)
    {f} (hf : f ∈ P.bills t i A) :
    f ∈ betweenEdges A (P.C i) ∨ f ∈ betweenEdges A (D.biUnion id) := by
  obtain ⟨E,l,hf'⟩ := P.locate ha hf
  by_cases h : E = (P.step i).C
  · subst E; exact .inl hf'
  obtain ⟨g,hg,hgc⟩ := k.purchase hT hn he hc
  obtain ⟨g',hg',hgc'⟩ := l.purchase hT h (mem_inter.mp hf).1 (l.crosses ha hf')
  have heq := card_le_one.mp hm _ hg _ hg'
  have hs := (mem_filter.mp (mem_inter.mp (mem_filter.mp hg).1).2).2
  have h' := k.unique l hs hgc (heq.symm ▸ hgc')
  exact .inr (h'.symm ▸ hf')

theorem primary_only (hT : Greedy P.priorityKey T)
    (hm : (P.extras T t i).card = 0) (ha : A ∈ (P.step i).ends) :
    P.bills t i A ⊆ betweenEdges A (P.C i) := by
  intro e he
  obtain ⟨D,k,h⟩ := P.locate ha he
  by_cases hn : D = (P.step i).C
  · subst D; exact h
  obtain ⟨g,hg,-⟩ := k.purchase hT hn (mem_inter.mp he).1 (k.crosses ha h)
  exact (notMem_empty g (card_eq_zero.mp hm ▸ hg)).elim

namespace Realized
variable (Q : Realized P T)

theorem in_tree (i : Fin P.m) : Q.plan.a i ∈ T ∧ Q.plan.b i ∈ T := by
  change Q.plan.a i ∈ T.val ∧ Q.plan.b i ∈ T.val
  rw [← Q.full,Incidence.Plan.full]
  exact ⟨Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inr
    (RecursiveTSP.Pricing.mem_copies.mpr ⟨i,mem_univ _,rfl⟩)))),
    Multiset.mem_add.mpr (.inr (RecursiveTSP.Pricing.mem_copies.mpr ⟨i,mem_univ _,rfl⟩))⟩

theorem counted (hT : Greedy P.priorityKey T) (t : ℝ) (i : Fin P.m) :
    (if c (Q.plan.a i) < t then 1 else 0) + (if c (Q.plan.b i) < t then 1 else 0) +
      (P.extras T t i).card ≤ (P.bought T t i).card := by
  let S (k : ℕ) := (P.bought T t i).filter fun e => P.kind e = k
  have aux (k : ℕ) (e : Label n) (he : e ∈ T)
      (hs : P.stage e = i.val+1) (hk : P.kind e = k) :
      (if c e < t then 1 else 0) ≤ (S k).card := by
    split
    · rename_i hl
      exact card_pos.mpr ⟨e,mem_filter.mpr ⟨mem_inter.mpr ⟨he,
        mem_filter.mpr ⟨mem_filter.mpr ⟨subset_edgeFinset_of_isSpanningTree hT.tree he,hl⟩,hs⟩⟩,hk⟩⟩
    · exact Nat.zero_le _
  have ha := aux 0 _ (Q.in_tree i).1 (Q.mate i).1 (Q.mate i).2.1
  have hb := aux 1 _ (Q.in_tree i).2 (Q.second i).1 (Q.second i).2.1
  have hd {j k : ℕ} (h : j ≠ k) : Disjoint (S j) (S k) :=
    disjoint_left.mpr fun _ hu hv => h ((mem_filter.mp hu).2.symm.trans (mem_filter.mp hv).2)
  have hsub : (S 0 ∪ S 1) ∪ S 2 ⊆ P.bought T t i :=
    union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
  have h := card_le_card hsub
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hd (by decide),hd (by decide)⟩),
    card_union_of_disjoint (hd (by decide))] at h
  exact (Nat.add_le_add (Nat.add_le_add ha hb) (le_refl _)).trans h

end Realized
end Reservations.Bands.Schedules
