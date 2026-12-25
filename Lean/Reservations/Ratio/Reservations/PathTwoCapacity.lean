import Reservations.PathSaturatedPrice
import Reservations.PathGroupedCycles

/-!
# Section 6.4, capacity of one skipped end at a terminal

Among edges incident to a vertex, at most one is indispensable for
reaching any particular endpoint. Hence at most two can separate the
ends of a fixed omitted link. This argument only needs connectivity
to those ends in the original tree.
-/
noncomputable section
namespace Reservations.Paths.Search
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price SimpleGraph Graphic Bands
set_option maxHeartbeats 2600000
variable {n : ℕ} {H s : Labels n} {u v : Fin n} {e f p : Label n}

theorem alternative_reach (h : (edgeGraph H).Reachable u v) (he : u ∈ e) (hf : u ∈ f)
    (hne : e ≠ f) :
    (edgeGraph (H.erase e)).Reachable u v ∨ (edgeGraph (H.erase f)).Reachable u v := by
  refine propagate_reachable h (fun w =>
    (edgeGraph (H.erase e)).Reachable u w ∨ (edgeGraph (H.erase f)).Reachable u w)
      (Or.inl (Reachable.refl _)) ?_
  intro a b hh hab
  obtain ⟨hc,hne'⟩ := edgeGraph_adj.mp hab
  by_cases hb : u = b
  · exact Or.inl (hb ▸ Reachable.refl _)
  by_cases ha : u = a
  · subst a
    by_cases hd : s(u,b) = e
    · exact Or.inr (Adj.reachable (edgeGraph_adj.mpr
        ⟨mem_erase.mpr ⟨fun hf => hne (hd.symm.trans hf),hc⟩,hne'⟩))
    exact Or.inl (Adj.reachable (edgeGraph_adj.mpr ⟨mem_erase.mpr ⟨hd,hc⟩,hne'⟩))
  have key (k : Label n) (hk : u ∈ k) : (edgeGraph (H.erase k)).Adj a b :=
    edgeGraph_adj.mpr ⟨mem_erase.mpr ⟨fun eq =>
      (Sym2.mem_iff.mp (eq.symm ▸ hk)).elim ha hb,hc⟩,hne'⟩
  exact hh.imp (fun h => h.trans (key _ he).reachable) (fun h => h.trans (key _ hf).reachable)

theorem two_per_terminal (hs : ∀ e ∈ s, u ∈ e) (h : joined H p)
    (hp : ∀ e ∈ s, ¬joined (H.erase e) p) : s.card ≤ 2 := by
  induction p using Sym2.ind with
  | _ i j =>
    change (edgeGraph H).Reachable i j at h
    by_cases hi : (edgeGraph H).Reachable u i
    · let bad (v : Fin n) := s.filter fun e => ¬(edgeGraph (H.erase e)).Reachable u v
      have one (v : Fin n) (hv : (edgeGraph H).Reachable u v) : (bad v).card ≤ 1 := by
        refine card_le_one.mpr fun e he f hf => by_contra fun hne => ?_
        obtain ⟨he,he'⟩ := mem_filter.mp he
        obtain ⟨hf,hf'⟩ := mem_filter.mp hf
        exact (alternative_reach hv (hs _ he) (hs _ hf) hne).elim he' hf'
      have sub : s ⊆ bad i ∪ bad j := by
        intro e he
        by_cases hm : (edgeGraph (H.erase e)).Reachable u i
        · exact mem_union_right _ (mem_filter.mpr ⟨he,fun hj => hp _ he (hm.symm.trans hj)⟩)
        exact mem_union_left _ (mem_filter.mpr ⟨he,hm⟩)
      exact (card_le_card sub).trans ((card_union_le _ _).trans
        (Nat.add_le_add (one i hi) (one j (hi.trans h))))
    have he : s = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun e he => hp e he ?_
      change (edgeGraph (H.erase e)).Reachable i j
      have hk := propagate_reachable h (fun z =>
        (edgeGraph H).Reachable i z ∧ (edgeGraph (H.erase e)).Reachable i z)
        ⟨Reachable.refl _,Reachable.refl _⟩
      refine (hk ?_).2
      intro a b ha hab
      refine ⟨ha.1.trans hab.reachable,ha.2.trans (Adj.reachable (edgeGraph_adj.mpr
        ⟨mem_erase.mpr ⟨?_,(edgeGraph_adj.mp hab).1⟩,hab.ne⟩))⟩
      rintro rfl
      rcases Sym2.mem_iff.mp (hs _ he) with rfl|rfl
      · exact hi ha.1.symm
      exact hi (ha.1.trans hab.reachable).symm
    simp [he]

end Reservations.Paths.Search
#print axioms Reservations.Paths.Search.two_per_terminal
