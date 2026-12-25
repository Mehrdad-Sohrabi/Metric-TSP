import Reservations.SiteChronology

/-! # Extending the forest of scheduled contacts, and injection into the added edges -/
noncomputable section
namespace Reservations.Bands.Region.Schedule.TimedContacts
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price SimpleGraph Paths.Graphic
open Residual Exposure
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  {q : Schedule R R.children} {I : Type} (P : q.TimedContacts I)

theorem link_injective : Function.Injective P.link := by
  intro i j he
  by_contra hn
  obtain ⟨k,hk,hsep⟩ := P.earliest {i,j} (by simp)
  have ne (r t : I) (ht : P.side r (P.source t) ↔ P.side r (P.target t))
      (he : P.link r = P.link t) : False := by
    apply P.side_ne r
    rcases Sym2.eq_iff.mp he with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · rw [h₁,h₂]
      exact ht
    · rw [h₁,h₂]
      exact ht.symm
  simp only [mem_insert,mem_singleton] at hk
  rcases hk with hk|hk
  · subst k
    exact ne i j (hsep j (mem_erase.mpr ⟨Ne.symm hn,mem_insert_of_mem (mem_singleton_self _)⟩)) he
  · subst k
    exact ne j i (hsep i (mem_erase.mpr ⟨hn,mem_insert_self _ _⟩)) he.symm

theorem acyclic (B : q.BlockTrees) (S : Finset I) :
    (edgeGraph (q.liftEdges B.all ∪ S.image P.link)).IsAcyclic := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|h
    · rw [image_empty,union_empty]
      exact q.lift_acyclic B.forest.acyclic
    obtain ⟨i,hi,hs⟩ := P.earliest S h
    have hprev := ih _ (erase_ssubset hi)
    let H := edgeGraph (q.liftEdges B.all ∪ (S.erase i).image P.link)
    have sep {u v} (he : H.Adj u v) : P.side i u ↔ P.side i v := by
      rcases mem_union.mp (edgeGraph_adj.mp he).1 with he|he
      · exact P.rest_side i (P.base B i he)
      obtain ⟨j,hj,he⟩ := mem_image.mp he
      rcases Sym2.eq_iff.mp he with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
      · rw [← h₁,← h₂]
        exact hs j hj
      · rw [← h₁,← h₂]
        exact (hs j hj).symm
    have sep_walk {u v} (w : H.Walk u v) : P.side i u ↔ P.side i v := by
      induction w with
      | nil => exact Iff.rfl
      | cons ha _ ih' => exact (sep ha).trans ih'
    have hn : ¬ H.Reachable (P.source i) (P.target i) := by
      rintro ⟨w⟩
      exact P.side_ne i (sep_walk w)
    refine IsAcyclic.anti ?_ (hprev.sup_edge_of_not_reachable hn)
    intro u v h
    obtain ⟨he,hne⟩ := edgeGraph_adj.mp h
    rw [sup_adj,edge_adj]
    rcases mem_union.mp he with hb|hh
    · exact Or.inl (edgeGraph_adj.mpr ⟨mem_union_left _ hb,hne⟩)
    obtain ⟨j,hj,he⟩ := mem_image.mp hh
    by_cases hj' : j = i
    · subst j
      exact Or.inr ⟨Sym2.eq_iff.mp he.symm,hne⟩
    exact Or.inl (edgeGraph_adj.mpr ⟨mem_union_right _
      (mem_image.mpr ⟨j,mem_erase.mpr ⟨hj',hj⟩,he⟩),hne⟩)

theorem complete [Fintype I] (B : q.BlockTrees) :
    ∃ E : Completion B, ∀ i, P.link i ∈ E.added := by
  have sub : q.liftEdges B.all ∪ univ.image P.link ⊆ R.fullEdges :=
    union_subset (q.lift_sub B.sub) (image_subset_iff.mpr fun i _ => P.edge i)
  obtain ⟨A,hA,hs⟩ := Paths.Graphic.extend R.fullEdges_sub sub (P.acyclic B univ)
  refine ⟨⟨A,hA,subset_union_left.trans hs⟩,fun i => mem_sdiff.mpr
    ⟨hs (mem_union_right _ (mem_image_of_mem P.link (mem_univ i))),?_⟩⟩
  intro hb
  exact P.source_out i (P.base B i hb).2.1

end Reservations.Bands.Region.Schedule.TimedContacts
