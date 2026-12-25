import Reservations.ProposalBatch

/-!
# Two prescribed poles on a fixed sample
The test uses the two connected regions, an edge at the other pole,
one internal crossing and one exit. The tree structure outside the
root ensures that the connecting edge is unique.
-/
noncomputable section
namespace Reservations.Exterior.Proposals
open Finset TSPGap RecursiveTSP.Pricing Exchange Trees
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 5300
variable {n : ℕ} {c x : Vec n} {r : Fin n} {G : Edges n} {P I U V K : Shore n}

def ForestAway (G : Edges n) (r : Fin n) : Prop :=
  ∀ e ∈ G, Free r e → ∃ K, Splits G r e K

theorem no_cut (hs : Spans G P) (hr : r ∉ P) {e : Label n}
    (hsplit : Splits G r e K) (ho : e ∉ internalEdges P)
    {u v : Fin n} (hu : u ∈ P) (hv : v ∈ P) : u ∈ K ↔ v ∈ K := by
  by_cases he : u = v
  · rw [he]
  have he' : s(u,v) ∉ cutEdges K := by
    intro h
    have h₁ : s(u,v) ∈ cutEdges (∅ : Shore n) := by
      refine cuts_agree hs ?_ _ (mem_inter.mpr ⟨h,mem_internalEdges_pair.mpr ⟨he,hu,hv⟩⟩)
      intro f hf hs
      rw [hsplit f hf (free_inside hr hs)]
      exact iff_of_false (fun hh => ho (hh ▸ hs))
        (fun hh => by obtain ⟨a,ha,_⟩ := mem_cutEdges_iff''.mp hh; exact notMem_empty a ha)
    simp [mem_cutEdges_pair] at h₁
  rw [mem_cutEdges_pair] at he'
  tauto

theorem unique_join (ht : ForestAway G r) (hj : Disjoint I P)
    (hr : r ∉ P) (hr' : r ∉ I) (hP : Spans G P) (hI : Spans G I)
    {e f : Label n} (he : e ∈ G) (hf : f ∈ G)
    (hee : e ∈ betweenEdges P I) (hff : f ∈ betweenEdges P I) : f = e := by
  have split (e : Label n) (h : e ∈ betweenEdges P I) :
      ∃ a ∈ P, ∃ b ∈ I, e = s(a,b) := by
    induction e using Sym2.ind with
    | _ a b =>
      rcases mem_betweenEdges_pair.mp h with ⟨ha,hb⟩|⟨hb,ha⟩
      · exact ⟨a,ha,b,hb,rfl⟩
      exact ⟨b,hb,a,ha,Sym2.eq_swap⟩
  have free (e : Label n) (h : e ∈ betweenEdges P I) : Free r e := by
    obtain ⟨a,ha,b,hb,rfl⟩ := split _ h
    exact mem_internalEdges_pair.mpr ⟨fun he => disjoint_left.mp hj hb (he ▸ ha),
      mem_compl.mpr fun h => hr ((mem_singleton.mp h) ▸ ha),
      mem_compl.mpr fun h => hr' ((mem_singleton.mp h) ▸ hb)⟩
  obtain ⟨K,hK⟩ := ht e he (free e hee)
  have hec := (hK e he (free e hee)).mpr rfl
  refine (hK f hf (free f hff)).mp ?_
  obtain ⟨a,ha,b,hb,rfl⟩ := split _ hee
  obtain ⟨u,hu,v,hv,rfl⟩ := split _ hff
  have h1 := no_cut hP hr hK (fun h => disjoint_left.mp hj hb
    (mem_internalEdges_pair.mp h).2.2) ha hu
  have h2 := no_cut hI hr' hK (fun h => disjoint_left.mp hj (mem_internalEdges_pair.mp h).2.1 ha) hb hv
  rw [mem_cutEdges_pair,h1,h2] at hec
  exact mem_cutEdges_pair.mpr hec

structure Occurs (G : Edges n) (P I U V : Shore n) : Prop where
  inside : Spans G P
  witness : Spans G I
  link : ∃ e ∈ G, e ∈ betweenEdges V I
  one : count G (inner P U) = 1
  outerOne : count G (outer P U) = 1

theorem between_mono {V P I : Shore n} (hv : V ⊆ P) :
    betweenEdges V I ⊆ betweenEdges P I := by
  intro e he
  induction e using Sym2.ind with
  | _ a b =>
    exact mem_betweenEdges_pair.mpr ((mem_betweenEdges_pair.mp he).imp
      (fun h => ⟨hv h.1,h.2⟩) (fun h => ⟨hv h.1,h.2⟩))

namespace Occurs
variable (o : Occurs G P I U V)
include o

theorem join (hv : V ⊆ P) (hi : Disjoint I P) : Spans G (P ∪ I) := by
  obtain ⟨e,he,hh⟩ := o.link
  have h : (P ∪ I) \ P = I := by
    ext v; simp
    have := fun (h : v ∈ I) => disjoint_left.mp hi h
    tauto
  refine join_sides (U:=P) subset_union_left ?_ he o.inside (by rw [h];exact o.witness)
  rw [inner_eq subset_union_left,h]
  exact between_mono hv hh

theorem exclude (ht : ForestAway G r) (hi : Disjoint I P)
    (hp : r ∉ P) (hr : r ∉ I) (hu : U ⊆ P) (hv : V ⊆ P) (hv' : Disjoint V U)
    {e : Label n} (he : e ∈ G) (hc : e ∈ betweenEdges U I) : False := by
  obtain ⟨f,hf,hf'⟩ := o.link
  obtain rfl := unique_join ht hi hp hr o.inside o.witness he hf
    (between_mono hu hc) (between_mono hv hf')
  induction f using Sym2.ind with
  | _ a b =>
    rw [mem_betweenEdges_pair] at hc hf'
    rcases hc with h|h <;> rcases hf' with h'|h'
    · exact disjoint_left.mp hv' h'.1 h.1
    · exact disjoint_left.mp hi h'.2 (hu h.1)
    · exact disjoint_left.mp hi h'.2 (hu h.1)
    exact disjoint_left.mp hv' h'.1 h.1

theorem asymmetric (ht : ForestAway G r) (hi : Disjoint I P)
    (hp : r ∉ P) (hr : r ∉ I) (hu : U ⊆ P) (hv : V ⊆ P) (hv' : Disjoint V U) :
    ¬Occurs G P I V U := by
  intro h
  obtain ⟨e,he,hc⟩ := h.link
  exact o.exclude ht hi hp hr hu hv hv' he hc

theorem propose (ht : ForestAway G r) (hi : Disjoint I P)
    (hp : r ∉ P) (hr : r ∉ I) (hu : U ⊆ P) (hv : V ⊆ P) (hv' : Disjoint V U) :
    ∃ e ∈ G, e ∈ inner P U ∧ ∀ f ∈ G, f ∈ inner (P ∪ I) U → f = e := by
  obtain ⟨e,he⟩ := Multiset.card_eq_one.mp o.one
  have he' : e ∈ G.filter (fun f => f ∈ inner P U) := by
    rw [he]; exact Multiset.mem_singleton_self _
  obtain ⟨heg,hei⟩ := Multiset.mem_filter.mp he'
  refine ⟨e,heg,hei,?_⟩
  intro f hf hfi
  have hsub : f ∈ inner P U := by
    obtain ⟨hc,hm⟩ := mem_inter.mp hfi
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_cutEdges_iff''.mp hc
    obtain ⟨hne,_,hb'⟩ := mem_internalEdges_pair.mp hm
    have hbi : b ∉ I := fun h => o.exclude ht hi hp hr hu hv hv' hf
      (mem_betweenEdges_pair.mpr (.inl ⟨ha,h⟩))
    exact mem_inter.mpr ⟨hc,mem_internalEdges_pair.mpr
      ⟨hne,hu ha,(mem_union.mp hb').resolve_right hbi⟩⟩
  have hh := Multiset.mem_filter.mpr ⟨hf,hsub⟩
  rw [he] at hh
  exact Multiset.mem_singleton.mp hh

end Occurs
end Reservations.Exterior.Proposals
#print axioms Reservations.Exterior.Proposals.Occurs.propose
#print axioms Reservations.Exterior.Proposals.Occurs.asymmetric
