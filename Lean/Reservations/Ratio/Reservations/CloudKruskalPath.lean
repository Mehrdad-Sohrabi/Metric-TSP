import Reservations.PathTodayExchange
import Reservations.PathGroupedCycles

/-! # A second incident edge on the fundamental cycle

A terminal touched by the retained mate of an omitted end is an
internal vertex on the fundamental path. At least one other terminal
edge lies on that path and can be charged to the same omission.
-/
noncomputable section
namespace Reservations.Paths.Search
open TSPGap Finset Classical SimpleGraph Graphic Bands RecursiveTSP RecursiveTSP.Price
set_option maxHeartbeats 3400000
set_option maxRecDepth 8192
variable {m : ℕ} {H F : Labels m} {v : Fin m} {e p : Label m}

theorem second_crossing (h : (edgeGraph H).IsAcyclic) (hp : joined H p)
    (he : ¬joined (H.erase e) p) (hv : v ∈ e) (hn : v ∉ p) :
    ∃ r ∈ H, v ∈ r ∧ r ≠ e ∧ ¬joined (H.erase r) p := by
  induction p using Sym2.ind with
  | _ a b =>
    change (edgeGraph H).Reachable a b at hp
    obtain ⟨W,path⟩ := hp.some.toPath
    have on (r) (hr : r ∈ W.edges) : r ∈ H := by
      have hh := W.edges_subset_edgeSet hr
      induction r using Sym2.ind with
      | _ i j => exact (edgeGraph_adj.mp hh).1
    have hit : e ∈ W.edges := by
      by_contra no
      apply he
      change (edgeGraph (H.erase e)).Reachable a b
      refine ⟨W.transfer _ ?_⟩
      intro r hr
      have hh := W.edges_subset_edgeSet hr
      induction r using Sym2.ind with
      | _ i j =>
        exact edgeGraph_adj.mpr ⟨mem_erase.mpr ⟨fun eq => no (eq ▸ hr),on _ hr⟩,
          (edgeGraph_adj.mp hh).2⟩
    have needed (r) (hr : r ∈ W.edges) : ¬joined (H.erase r) s(a,b) := by
      intro ok
      change (edgeGraph (H.erase r)).Reachable a b at ok
      obtain ⟨Y,good⟩ := ok.some.toPath
      have sub : ∀ f ∈ Y.edges, f ∈ (edgeGraph H).edgeSet := by
        intro f hf
        have hh := Y.edges_subset_edgeSet hf
        induction f using Sym2.ind with
        | _ i j => exact edgeGraph_mono (erase_subset _ _) hh
      have same := (h.subsingleton_path a b).elim ⟨W,path⟩ ⟨Y.transfer _ sub,by rwa [Walk.isPath_transfer]⟩
      have eq : W = Y.transfer _ sub := congrArg Subtype.val same
      rw [eq,Walk.edges_transfer] at hr
      have hh := Y.edges_subset_edgeSet hr
      induction r using Sym2.ind with
      | _ i j => exact (mem_erase.mp (edgeGraph_adj.mp hh).1).1 rfl
    have hvW : v ∈ W.support := Walk.mem_support_iff_exists_mem_edges.mpr (.inr ⟨_,hit,hv⟩)
    rw [Sym2.mem_iff,not_or] at hn
    have hn₁ : ¬ (W.takeUntil v hvW).Nil := Walk.not_nil_of_ne (Ne.symm hn.1)
    have hn₂ : ¬ (W.dropUntil v hvW).Nil := Walk.not_nil_of_ne hn.2
    have hl := Walk.mk_penultimate_end_mem_edges hn₁
    have hf := Walk.mk_start_snd_mem_edges hn₂
    have split : W.edges = (W.takeUntil v hvW).edges ++ (W.dropUntil v hvW).edges := by
      conv_lhs => rw [← W.take_spec hvW]
      exact Walk.edges_append _ _
    have hl' : s((W.takeUntil v hvW).penultimate,v) ∈ W.edges := by
      rw [split]; exact List.mem_append_left _ hl
    have hf' : s(v,(W.dropUntil v hvW).snd) ∈ W.edges := by
      rw [split]; exact List.mem_append_right _ hf
    by_cases l : s((W.takeUntil v hvW).penultimate,v) = e
    · refine ⟨_,on _ hf',Sym2.mem_mk_left _ _,?_,needed _ hf'⟩
      intro eq
      have nd := path.edges_nodup
      rw [split] at nd
      exact List.disjoint_of_nodup_append nd hl ((eq.trans l.symm) ▸ hf)
    exact ⟨_,on _ hl',Sym2.mem_mk_right _ _,l,needed _ hl'⟩

end Reservations.Paths.Search
#print axioms Reservations.Paths.Search.second_crossing
