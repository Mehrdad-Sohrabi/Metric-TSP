import Reservations.SiteChronologyTree

/-!
# Independence of prescribed contacts relative to any later forest

This is the extension step for the reverse completion used in the stopping
test. The separating cuts in SiteChronology depend only on the graph of
remaining children and hence still work after changing its internal forest.
-/
noncomputable section
namespace Reservations.Bands.Region
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price SimpleGraph Paths.Graphic
open Residual Exposure
set_option maxHeartbeats 2400000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} (R : Region d)

/-- All child edges still present immediately after s. -/
def afterEdges (s : Step n) := R.fullEdges.filter fun e => ∀ u ∈ e, R.childAt u ∈ s.rest

theorem afterEdges_mono {s t : Step n} (h : s.rest ⊆ t.rest) :
    R.afterEdges s ⊆ R.afterEdges t := fun _ he =>
  mem_filter.mpr ⟨(mem_filter.mp he).1,fun u hu => h ((mem_filter.mp he).2 u hu)⟩

theorem afterEdges_mk {s : Step n} {u v : Fin R.children.card} :
    s(u,v) ∈ R.afterEdges s ↔
      (remaining R.graph s.rest).Adj (R.childAt u) (R.childAt v) := by
  rw [afterEdges,mem_filter,R.mem_fullEdges]
  constructor
  · rintro ⟨hh,hm⟩
    exact ⟨hh,hm u (Sym2.mem_mk_left ..),hm v (Sym2.mem_mk_right ..)⟩
  · rintro ⟨h,hu,hv⟩
    refine ⟨h,fun w hw => ?_⟩
    rcases Sym2.mem_iff.mp hw with rfl|rfl
    · exact hu
    · exact hv

namespace Schedule
variable {R} {q : Schedule R R.children} {I : Type}

theorem forest_after (B : q.BlockTrees) {s : Step n} (hs : s ∈ q.steps) :
    q.liftEdges B.all ⊆ R.afterEdges s := by
  intro e he
  refine mem_filter.mpr ⟨q.lift_sub B.sub he,fun i hi => ?_⟩
  obtain ⟨e,_,rfl⟩ := mem_image.mp he
  obtain ⟨a,_,ha⟩ := Sym2.mem_map.mp hi
  rw [← ha,q.reinsert_eq]
  exact q.after s hs (q.U_mem a)

namespace TimedContacts
variable (P : q.TimedContacts I)

theorem before {s : Step n} (hs : s ∈ q.steps) (i : I) (hn : P.link i ∉ R.afterEdges s) :
    s.rest ⊆ (P.whenAt i).rest := by
  by_cases he : s = P.whenAt i
  · exact he ▸ Subset.refl _
  rcases q.order _ hs _ (P.scheduled i) he with ha|ha
  · apply False.elim ∘ hn
    exact R.afterEdges_mk.mpr ⟨R.mem_fullEdges.mp (P.edge i),
      ha (Step.ends_sub (q.selected _ (P.scheduled i)).toAvailable (P.starts i)),
      ha ((P.whenAt i).rest_sub (P.ends i))⟩
  exact s.rest_sub.trans ha

theorem relative_independent {s : Step n} (hs : s ∈ q.steps)
    {W : Labels R.children.card} (hw : W ⊆ R.afterEdges s)
    (hac : (edgeGraph W).IsAcyclic) (S : Finset I)
    (hon : ∀ i ∈ S, P.link i ∉ R.afterEdges s) :
    (edgeGraph (W ∪ S.image P.link)).IsAcyclic := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|h
    · rwa [image_empty,union_empty]
    obtain ⟨i,hi,hsep⟩ := P.earliest S h
    have hprev := ih _ (erase_ssubset hi) (fun j hj => hon j (mem_erase.mp hj).2)
    have hb := R.afterEdges_mono (P.before hs i (hon i hi))
    let H := edgeGraph (W ∪ (S.erase i).image P.link)
    have hstep {u v} (ha : H.Adj u v) : P.side i u ↔ P.side i v := by
      rcases mem_union.mp (edgeGraph_adj.mp ha).1 with he|he
      · exact P.rest_side i (R.afterEdges_mk.mp (hb (hw he)))
      obtain ⟨j,hj,he⟩ := mem_image.mp he
      rcases Sym2.eq_iff.mp he with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
      · rw [← h₁,← h₂]
        exact hsep j hj
      rw [← h₁,← h₂]
      exact (hsep j hj).symm
    have hn : ¬ H.Reachable (P.source i) (P.target i) := fun hr => P.side_ne i
      (Bands.propagate_reachable hr (fun u => P.side i (P.source i) ↔ P.side i u)
        Iff.rfl (fun _ _ ha he => ha.trans (hstep he)))
    refine IsAcyclic.anti ?_ (hprev.sup_edge_of_not_reachable hn)
    intro u v ha
    obtain ⟨he,hne⟩ := edgeGraph_adj.mp ha
    rw [sup_adj,edge_adj]
    rcases mem_union.mp he with he|he
    · exact Or.inl (edgeGraph_adj.mpr ⟨mem_union_left _ he,hne⟩)
    obtain ⟨j,hj,he⟩ := mem_image.mp he
    by_cases hj' : j = i
    · subst j
      exact Or.inr ⟨Sym2.eq_iff.mp he.symm,hne⟩
    exact Or.inl (edgeGraph_adj.mpr ⟨mem_union_right _
      (mem_image.mpr ⟨j,mem_erase.mpr ⟨hj',hj⟩,he⟩),hne⟩)

variable [Fintype I]

def required (B : q.BlockTrees) := q.liftEdges B.all ∪ univ.image P.link

theorem compatible (B : q.BlockTrees) {s : Step n} (hs : s ∈ q.steps)
    (W : Labels R.children.card) (hw : W ⊆ R.afterEdges s)
    (hac : (edgeGraph W).IsAcyclic) (hkeep : P.required B ∩ R.afterEdges s ⊆ W) :
    (edgeGraph (P.required B ∪ W)).IsAcyclic := by
  let S := univ.filter fun i => P.link i ∉ R.afterEdges s
  have hh : P.required B ∪ W ⊆ W ∪ S.image P.link := by
    intro e he
    rcases mem_union.mp he with he|he
    · by_cases ht : e ∈ R.afterEdges s
      · exact mem_union_left _ (hkeep (mem_inter.mpr ⟨he,ht⟩))
      rcases mem_union.mp he with he|he
      · exact (ht (forest_after B hs he)).elim
      obtain ⟨i,hi,rfl⟩ := mem_image.mp he
      exact mem_union_right _ (mem_image_of_mem P.link (mem_filter.mpr ⟨hi,ht⟩))
    exact mem_union_left _ he
  exact isAcyclic_of_subset hh (P.relative_independent hs hw hac S (fun _ h => (mem_filter.mp h).2))

end TimedContacts
end Schedule
end Reservations.Bands.Region
