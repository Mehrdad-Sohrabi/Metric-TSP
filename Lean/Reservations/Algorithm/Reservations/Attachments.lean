import Reservations.Incidence

/-!
# Restoring attachment tests before the ordinary pair list

The additional edges can be switches within reached pieces, or
anchors of active connectors. At restoration time their allowed
endpoints need only be joined in the graph of earlier edges.
-/
noncomputable section
namespace Reservations.Incidence.Plan
open Finset TSPGap RecursiveTSP.Pricing
set_option maxHeartbeats 1400000

variable {n m k : ℕ} {c x : Vec n}

/-- Each reserved attachment joins two endpoint sets. Its test shore
can differ from the endpoint sets. This permits a cut at a single
child even when a larger piece is already connected. -/
structure Attachments (P : Plan n m) (k : ℕ) where
  core : Edges n
  edge : Fin k → Label n
  U : Fin k → Finset (Fin n)
  A : Fin k → Finset (Fin n)
  B : Fin k → Finset (Fin n)
  S : Fin k → Finset (Label n)
  base : P.G = core + copies univ edge
  joined : ∀ i, Joined (core + copies (Iio i) edge) (A i) ∧
    Joined (core + copies (Iio i) edge) (B i)
  link : ∀ i, Links (A i) (B i) (edge i)
  allow : ∀ i e, e ∈ S i → Links (A i) (B i) e

namespace Attachments
variable {P : Plan n m} (E : Attachments P k)
    {K R : Fin m → Label n} {A : Finset (Fin n)}

def keep (K : Fin m → Label n) := E.core + copies univ K

def restoreSet := Sum.elim E.S P.S

def restored (K rep : Fin m → Label n) (J : Finset (Label n)) :=
  E.keep K + J.val + copies (missed univ E.restoreSet J) (Sum.elim E.edge rep)

theorem same_cut {G : Edges n} {U V : Finset (Fin n)} {a b : Label n}
    (hu : Joined G U) (hv : Joined G V) (none : ∀ e ∈ G, e ∉ cutEdges A)
    (ha : Links U V a) (hb : Links U V b) (ac : a ∈ cutEdges A) :
    b ∈ cutEdges A := by
  obtain ⟨u,h₁,v,h₂,rfl⟩ := ha
  obtain ⟨w,h₃,q,h₄,rfl⟩ := hb
  simp only [mem_cutEdges_pair,hu.same_side none h₁ h₃,hv.same_side none h₂ h₄] at ac ⊢
  tauto

theorem restore_edges (rep : Fin m → Label n) (J : Finset (Label n))
    (miss : ∀ e ∈ E.restored K rep J, e ∉ cutEdges A) (i : Fin k) :
    E.edge i ∉ cutEdges A := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro edge
    have prev : ∀ f ∈ E.core + copies (Iio i) E.edge, f ∉ cutEdges A := by
      intro f hf
      rcases Multiset.mem_add.mp hf with c|p
      · exact miss _ (Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl
          (Multiset.mem_add.mpr (.inl c))))))
      obtain ⟨j,hj,rfl⟩ := mem_copies.mp p
      exact ih j (mem_Iio.mp hj)
    have hm : Sum.inl i ∈ missed univ E.restoreSet J := by
      refine mem_filter.mpr ⟨mem_univ _,disjoint_left.mpr ?_⟩
      intro e he hs
      have h := same_cut (E.joined i).1 (E.joined i).2 prev (E.link i) (E.allow i e hs) edge
      exact miss _ (Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr
        (.inr (mem_val.mpr he))))) h
    exact miss _ (Multiset.mem_add.mpr (.inr (mem_copies.mpr ⟨_,hm,rfl⟩))) edge

theorem restore (hs : P.swapped K R) (rep : Fin m → Label n)
    (hr : ∀ i, rep i = R i ∨ rep i ∈ P.S i) (J : Finset (Label n)) :
    (support (E.restored K rep J)).Connected := by
  classical
  have hc := P.restore K R rep hs hr J
  have : Nonempty (Fin n) := hc.nonempty
  refine ⟨?_⟩
  intro a b
  by_contra bad
  let M := E.restored K rep J
  let A := univ.filter (fun v => (support M).Reachable a v)
  have ha : a ∈ A := mem_filter.mpr ⟨mem_univ _,SimpleGraph.Reachable.refl _⟩
  have hb : b ∉ A := fun h => bad (mem_filter.mp h).2
  have miss : ∀ e ∈ M, e ∉ cutEdges A := by
    intro e he he'
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_cutEdges_iff''.mp he'
    have huv : u ≠ v := fun eq => mem_compl.mp hv (eq ▸ hu)
    have adj : (support M).Adj u v := ⟨he,huv⟩
    exact mem_compl.mp hv (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hu).2.trans adj.reachable⟩)
  obtain ⟨walk⟩ := hc.preconnected a b
  obtain ⟨dart, -, hu, hv⟩ := walk.exists_boundary_dart {v | v ∈ A} ha hb
  have hcross : s(dart.fst,dart.snd) ∈ cutEdges A :=
    mem_cutEdges_iff''.mpr ⟨_,hu,_,mem_compl.mpr hv,rfl⟩
  have hmem : s(dart.fst,dart.snd) ∈
      P.G + copies univ K + J.val + copies (missed univ P.S J) rep := dart.adj.1
  generalize s(dart.fst,dart.snd) = f at hmem hcross
  rw [E.base] at hmem
  simp only [Multiset.mem_add] at hmem
  rcases hmem with (((hf|he)|hk)|hj)|hr'
  · exact miss _ (Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl
      (Multiset.mem_add.mpr (.inl hf)))))) hcross
  · obtain ⟨j,_,eq⟩ := mem_copies.mp he
    exact E.restore_edges rep J miss j (eq.symm ▸ hcross)
  · exact miss _ (Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl
      (Multiset.mem_add.mpr (.inr hk)))))) hcross
  · exact miss _ (Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inr hj)))) hcross
  obtain ⟨j,hj,eq⟩ := mem_copies.mp hr'
  have h : Sum.inr j ∈ missed univ E.restoreSet J :=
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩
  exact miss _ (Multiset.mem_add.mpr (.inr (mem_copies.mpr ⟨_,h,eq⟩))) hcross

end Attachments
end Reservations.Incidence.Plan
