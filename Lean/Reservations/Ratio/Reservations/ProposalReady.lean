import Reservations.ProposalFundamental
/-!
# Simultaneous exterior hits in Proposition ext:proposal
Removing an unneeded reservation from a separating cut toggles its
fundamental cut. All allowed hits have both ends on the same side
of each such cut. The last toggle leaves just the target crossing.
-/
noncomputable section
namespace Reservations.Exterior.Proposals
open Finset TSPGap RecursiveTSP.Pricing Exchange Trees
open scoped Classical
set_option maxHeartbeats 3200000
set_option maxRecDepth 5400
variable {n : ℕ} {ι : Type*} {c x : Vec n} {r : Fin n} {D : Finset ι}
  {P I C U : ι → Shore n} {F : Edges n} {p : ι → Label n}

def forbidden (P I C U : Shore n) := outer P U \ betweenEdges U (I ∩ C)

theorem denied_weight (x : Vec n) {P I C U : Shore n} (hu : U ⊆ P) (h : Disjoint I P) :
    ∑ e ∈ forbidden P I C U, x e = pairSum x U Pᶜ - pairSum x U (I ∩ C) := by
  have hs : betweenEdges U (I ∩ C) ⊆ outer P U := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      rw [mem_betweenEdges_pair] at he
      apply mem_betweenEdges_pair.mpr
      exact he.imp (fun hh => ⟨hh.1,mem_compl.mpr (disjoint_left.mp h (mem_inter.mp hh.2).1)⟩)
        (fun hh => ⟨hh.1,mem_compl.mpr (disjoint_left.mp h (mem_inter.mp hh.2).1)⟩)
  rw [forbidden,sum_sdiff_eq_sub hs,outer_weight x hu]
  rw [sum_betweenEdges x ((h.symm.mono_left hu).mono_right inter_subset_left)]

theorem permitted {P I C U : Shore n} {e : Label n} (hu : U ⊆ P)
    (he : e ∈ cutEdges U) (ok : e ∉ forbidden P I C U) :
    e ∈ internalEdges (P ∪ (I ∩ C)) := by
  by_cases h : e ∈ internalEdges P
  · exact internalEdges_mono subset_union_left h
  have he' : e ∈ betweenEdges U (I ∩ C) := by
    by_contra hh
    exact ok (mem_sdiff.mpr ⟨by rw [outer_eq hu];exact mem_sdiff.mpr ⟨he,h⟩,hh⟩)
  induction e using Sym2.ind with
  | _ a b =>
    have hn : a ≠ b := by
      rintro rfl
      simp [mem_cutEdges_pair] at he
    apply mem_internalEdges_pair.mpr
    rcases mem_betweenEdges_pair.mp he' with ⟨ha,hb⟩|⟨hb,ha⟩
    · exact ⟨hn,mem_union_left _ (hu ha),mem_union_right _ hb⟩
    exact ⟨hn,mem_union_right _ ha,mem_union_left _ (hu hb)⟩

structure Joint (x : Vec n) (r : Fin n) (F : Edges n) (D : Finset ι) (P U I C : ι → Shore n)
    (p : ι → Label n) : Prop extends Ready F D P U p where
  witness : Witnesses x r D P I
  free : ∀ i ∈ D, r ∉ P i
  joined : ∀ i ∈ D, Spans (F + copies D p) (P i ∪ I i)
  unique : ∀ i ∈ D, ∀ e ∈ F + copies D p,
    e ∈ inner (P i ∪ I i) (U i) → e = p i
  fund : ∀ i ∈ D, ∃ K, Splits (F + copies D p) r (p i) K
  above : ∀ i ∈ D, ∀ j ∈ D, P i ⊂ P j → ¬ Disjoint (I i) (P j) →
    (P i ∪ (I i ∩ C i)) ⊆ P j ∧
    ((P i ∪ (I i ∩ C i)) ⊆ U j ∨ Disjoint (P i ∪ (I i ∩ C i)) (U j))

namespace Joint
variable (h : Joint x r F D P U I C p)
include h

theorem distinct {i j : ι} (hi : i ∈ D) (hj : j ∈ D) (hne : i ≠ j) : p j ≠ p i := by
  intro he
  have h' := hierarchy_local h.hierarchy h.links i hi j hj hne
    (show p j ∈ internalEdges (P i) by rw [he];exact (mem_inter.mp (h.links i hi)).2)
  exact h'.2 (by rw [he];exact (mem_inter.mp (h.links i hi)).1)

theorem link_mem {i : ι} (hi : i ∈ D) : p i ∈ F + copies D p :=
  Multiset.mem_add.mpr (.inr (mem_copies.mpr ⟨i,hi,rfl⟩))

theorem link_free {i : ι} (hi : i ∈ D) : Free r (p i) :=
  free_inside (h.free i hi) (mem_inter.mp (h.links i hi)).2

theorem span_free {i : ι} (hi : i ∈ D) : r ∉ P i ∪ I i :=
  fun hr => (mem_union.mp hr).elim (h.free i hi) (h.witness.side i hi).root

theorem test_hit {i : ι} (hi : i ∈ D) {K : Shore n} (hk : Splits (F+copies D p) r (p i) K)
    {e : Label n} (he : e ∈ cutEdges (U i)) (hok : e ∈ internalEdges (P i ∪ I i)) :
    e ∈ cutEdges K := by
  refine cuts_agree (h.joined i hi) ?_ e (mem_inter.mpr ⟨he,hok⟩)
  intro f hf hfP
  rw [hk f hf (free_inside (h.span_free hi) hfP)]
  exact ⟨fun hh => h.unique i hi f hf (mem_inter.mpr ⟨hh,hfP⟩),
    fun hh => hh.symm ▸ (mem_inter.mp (h.links i hi)).1⟩

theorem avoid_outside {i j : ι} (hi : i ∈ D) {K : Shore n}
    (hk : Splits (F+copies D p) r (p j) K) (ho : p j ∉ internalEdges (P i ∪ I i))
    {e : Label n} (he : e ∈ internalEdges (P i ∪ I i)) : e ∉ cutEdges K := by
  have empty (f : Label n) : f ∉ cutEdges (∅ : Shore n) := by
    intro hh
    obtain ⟨v,hv,_⟩ := mem_cutEdges_iff''.mp hh
    exact notMem_empty v hv
  intro hcross
  have hh : e ∈ cutEdges (∅ : Shore n) := by
    refine cuts_agree (h.joined i hi) ?_ e (mem_inter.mpr ⟨hcross,he⟩)
    intro f hf hfP
    rw [hk f hf (free_inside (h.span_free hi) hfP)]
    exact iff_of_false (fun hx => ho (hx ▸ hfP)) (empty _)
  exact empty _ hh

theorem avoid_above {i j : ι} (hi : i ∈ D) (hj : j ∈ D)
    {K : Shore n} (hk : Splits (F+copies D p) r (p j) K)
    (hlt : P i ⊂ P j) (meet : ¬Disjoint (I i) (P j))
    {e : Label n} (he : e ∈ internalEdges (P i ∪ (I i ∩ C i))) : e ∉ cutEdges K := by
  obtain ⟨hsub,hone⟩ := h.above i hi j hj hlt meet
  intro hcross
  refine side_no_cross hone he ?_
  refine cuts_agree (h.localSpan j hj) ?_ e
    (mem_inter.mpr ⟨hcross,internalEdges_mono hsub he⟩)
  intro f hf hfP
  rw [hk f hf (free_inside (h.free j hj) hfP)]
  exact ⟨fun hh => hh.symm ▸ (mem_inter.mp (h.links j hj)).1,
    fun hh => h.unique j hj f hf (mem_inter.mpr
      ⟨hh,internalEdges_mono subset_union_left hfP⟩)⟩

theorem no_dependency {i j : ι} (hi : i ∈ D) (hj : j ∈ D)
    (ne : i ≠ j) (ho : ¬Arrow P I i j)
    {K : Shore n} (hk : Splits (F+copies D p) r (p j) K)
    {e : Label n} (he : e ∈ internalEdges (P i ∪ (I i ∩ C i))) : e ∉ cutEdges K := by
  have he' : e ∈ internalEdges (P i ∪ I i) :=
    internalEdges_mono (union_subset_union Subset.rfl inter_subset_left) he
  have hpj := (mem_inter.mp (h.links j hj)).2
  rcases h.hierarchy.apart i hi j hj ne with hd|⟨hlt,_⟩|⟨hlt,side⟩
  · have hi' : P j ⊆ (P i ∪ I i)ᶜ :=
      (h.witness.decideCell i hi j hj hd).resolve_left (fun h' => ho (.inr h'))
    have hh : Disjoint (P j) (P i ∪ I i) := disjoint_left.mpr fun _ hf => mem_compl.mp (hi' hf)
    exact h.avoid_outside hi hk (disjoint_left.mp (disjoint_internalEdges hh) hpj) he'
  · exact (ho (.inl hlt)).elim
  by_cases hm : Disjoint (I i) (P j)
  swap
  · exact h.avoid_above hi hj hk hlt hm he
  refine h.avoid_outside hi hk (fun h' => ?_) he'
  apply side_no_cross side _ (mem_inter.mp (h.links j hj)).1
  refine mem_internalEdges.mpr ⟨(mem_internalEdges.mp hpj).1,fun v hv => ?_⟩
  exact (mem_union.mp ((mem_internalEdges.mp h').2 v hv)).resolve_right
    (fun hI => disjoint_left.mp hm hI ((mem_internalEdges.mp hpj).2 v hv))

theorem ranked (level : ι → ℕ) (ord : ∀ i ∈ D, ∀ j ∈ D, Arrow P I i j → level j < level i) :
    RankedTests F D p (fun i => forbidden (P i) (I i) (C i) (U i)) U level := by
  refine ⟨h.connected,h.toReady.cut_odd,?_⟩
  intro i hi S hs hF hsmall e he hmiss
  have hit := permitted (h.hierarchy.child i hi) he hmiss
  let B := D.filter fun j => j ≠ i ∧ ¬level j < level i
  have hg : ∀ j ∈ B, p j ≠ p i ∧ ∃ A, Splits (F+copies D p) r (p j) A ∧ e ∉ cutEdges A := by
    intro j hj
    obtain ⟨hj,ne,hlt⟩ := mem_filter.mp hj
    obtain ⟨A,ha⟩ := h.fund j hj
    exact ⟨h.distinct hi hj ne.symm,A,ha,
      h.no_dependency hi hj ne.symm (fun h' => hlt (ord i hi j hj h')) ha hit⟩
  have occ : ∀ g ∈ F+copies D p, Free r g → g ∈ cutEdges S → g = p i ∨ ∃ j ∈ B, g = p j := by
    intro g hg _ hgs
    rcases Multiset.mem_add.mp hg with hf|hf
    · exact (hF g hf hgs).elim
    obtain ⟨j,hj,rfl⟩ := mem_copies.mp hf
    by_cases he : j = i
    · exact .inl (congrArg p he)
    exact .inr ⟨j,mem_filter.mpr ⟨hj,he,fun hlt => hsmall j hj hlt hgs⟩,rfl⟩
  obtain ⟨K,hk,hke⟩ := simplify_cut (h.link_mem hi) (h.link_free hi) B p hg S hs occ
  exact hke.mp (h.test_hit hi hk he (internalEdges_mono
    (union_subset_union Subset.rfl inter_subset_left) hit))

theorem tour (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n) :
    TourAt c (cost c (F+copies D p) + lpCost c x / 2 -
      ∑ i ∈ D, c (p i) * (1 - (pairSum x (U i) (P i)ᶜ - pairSum x (U i) (I i ∩ C i)))) := by
  obtain ⟨level,ord⟩ := h.witness.order hx
  have hdiag : ∀ i ∈ D, ¬ (p i).IsDiag := fun i hi =>
    (mem_internalEdges.mp (mem_inter.mp (h.links i hi)).2).1
  have hsum (i : ι) (hi : i ∈ D) : ∑ e ∈ forbidden (P i) (I i) (C i) (U i), x e =
      pairSum x (U i) (P i)ᶜ - pairSum x (U i) (I i ∩ C i) :=
    denied_weight x (h.hierarchy.child i hi) (h.witness.side i hi).off
  have hh := pricing_ranked hn hc hx F D p _ h.loopless hdiag (h.ranked level ord)
  have eq : (∑ i ∈ D, c (p i) * (1 - ∑ e ∈ forbidden (P i) (I i) (C i) (U i), x e)) =
      ∑ i ∈ D, c (p i) * (1 - (pairSum x (U i) (P i)ᶜ - pairSum x (U i) (I i ∩ C i))) :=
    sum_congr rfl fun i hi => by rw [hsum i hi]
  rw [eq] at hh
  exact hh

end Joint
end Reservations.Exterior.Proposals
#print axioms Reservations.Exterior.Proposals.Joint.tour
