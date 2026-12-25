import Reservations.ProposalOrder
import Reservations.SpecialRegion

/-!
# Fundamental cuts in the sampled tree
Rather than explicitly exchanging one edge at a time, toggle
fundamental cuts of unneeded reserved edges. A proposed hit is
unchanged whenever the two ends lie on the same side.
-/
noncomputable section
namespace Reservations.Exterior.Proposals
open Finset TSPGap RecursiveTSP.Pricing Exchange Trees SimpleGraph
open scoped Classical
set_option maxHeartbeats 2100000
set_option maxRecDepth 6100
variable {n : ℕ} {ι : Type*}

def Free (r : Fin n) (e : Label n) := e ∈ internalEdges ({r} : Shore n)ᶜ

def Splits (G : Edges n) (r : Fin n) (e : Label n) (A : Shore n) : Prop :=
  ∀ f ∈ G, Free r f → (f ∈ cutEdges A ↔ f = e)

theorem free_inside {r : Fin n} {U : Shore n} {e : Label n} (hr : r ∉ U)
    (he : e ∈ internalEdges U) : Free r e := by
  obtain ⟨hne,h⟩ := mem_internalEdges.mp he
  exact mem_internalEdges.mpr ⟨hne,fun v hv => mem_compl.mpr fun h' =>
    hr ((mem_singleton.mp h') ▸ h v hv)⟩

theorem tree_split {T : Finset (Label n)} (ht : IsSpanningTree n T)
    {e : Label n} (he : e ∈ T) :
    ∃ A : Shore n, ∀ f ∈ T, f ∈ cutEdges A ↔ f = e := by
  induction e using Sym2.ind with
  | _ a b =>
    have hn : a ≠ b := fun h => ht.1 _ he (Sym2.mk_isDiag_iff.mpr h)
    have hac := isAcyclic_edgeGraph_of_isSpanningTree ht
    have hd := Laminar.splitSide_disjoint T hac he hn
    have ha := Laminar.self_mem_splitSide T a b
    have hn' : b ∉ Laminar.splitSide T a b := fun h =>
      disjoint_left.mp hd h (Laminar.self_mem_splitSide T b a)
    refine ⟨Laminar.splitSide T a b,fun f hf => ⟨?_,?_⟩⟩
    · induction f using Sym2.ind with
      | _ u v =>
        intro h
        by_contra h'
        have huv : u ≠ v := fun h => ht.1 _ hf (Sym2.mk_isDiag_iff.mpr h)
        have hadj : ((edgeGraph T).deleteEdges {s(a,b)}).Adj u v :=
          deleteEdges_adj.mpr ⟨edgeGraph_adj.mpr ⟨hf,huv⟩,fun h => h' (Set.mem_singleton_iff.mp h)⟩
        rw [mem_cutEdges_pair,Laminar.mem_splitSide,Laminar.mem_splitSide] at h
        exact h.elim (fun hp => hp.2 (hp.1.trans hadj.reachable))
          (fun hp => hp.2 (hp.1.trans hadj.reachable.symm))
    · intro h
      rw [h]
      exact mem_cutEdges_pair.mpr (.inl ⟨ha,hn'⟩)

theorem sample_free {T : Sample n} {a b : RootLabel n} {e : Label (n+1)}
    (he : e ∈ sampled T a b) (hr : Free (Fin.last n) e) :
    ∃ f ∈ T.val, Sym2.map Fin.castSucc f = e := by
  have ho (c : RootLabel n) : e ≠ c.val := by
    obtain ⟨i,hi⟩ := root_end c
    intro hc
    rw [hc,hi] at hr
    exact mem_compl.mp (mem_internalEdges_pair.mp hr).2.1 (mem_singleton_self _)
  simp only [sampled,Multiset.mem_cons,Multiset.mem_map,mem_val] at he
  exact (he.resolve_left (ho a)).resolve_left (ho b)

theorem sample_split {T : Sample n} {a b : RootLabel n} {e : Label (n+1)}
    (he : e ∈ sampled T a b) (hr : Free (Fin.last n) e) :
    ∃ A : Shore (n+1), Splits (sampled T a b) (Fin.last n) e A := by
  obtain ⟨g,hg,rfl⟩ := sample_free he hr
  obtain ⟨A,hA⟩ := tree_split (mem_treeFamily.mp T.property) hg
  refine ⟨A.image Fin.castSucc,?_⟩
  intro f hf hfr
  obtain ⟨z,hz,rfl⟩ := sample_free hf hfr
  have hmem : Sym2.map Fin.castSucc z ∈ cutEdges (A.image Fin.castSucc) ↔ z ∈ cutEdges A := by
    induction z using Sym2.ind with
    | _ u v =>
      change s(u.castSucc,v.castSucc) ∈ cutEdges (A.image Fin.castSucc) ↔ _
      rw [mem_cutEdges_pair,mem_cutEdges_pair]
      simp [mem_image]
  rw [hmem,hA z hz]
  exact (Sym2.map.injective (Fin.castSucc_injective n)).eq_iff.symm

def flip (S A : Shore n) : Shore n := univ.filter fun v => (v ∈ S ↔ v ∉ A)

theorem flip_edge (S A : Shore n) (e : Label n) :
    e ∈ cutEdges (flip S A) ↔
      ((e ∈ cutEdges S ∧ e ∉ cutEdges A) ∨ (e ∈ cutEdges A ∧ e ∉ cutEdges S)) := by
  induction e using Sym2.ind with
  | _ u v =>
    simp only [mem_cutEdges_pair,flip,mem_filter,mem_univ,true_and]
    tauto

theorem simplify_cut {G : Edges n} {r : Fin n} {p e : Label n}
    (hp : p ∈ G) (hpr : Free r p) (B : Finset ι) (f : ι → Label n)
    (good : ∀ j ∈ B, f j ≠ p ∧ ∃ A, Splits G r (f j) A ∧ e ∉ cutEdges A)
    (S : Shore n) (hs : p ∈ cutEdges S)
    (occ : ∀ g ∈ G, Free r g → g ∈ cutEdges S → g = p ∨ ∃ j ∈ B, g = f j) :
    ∃ K : Shore n, Splits G r p K ∧ (e ∈ cutEdges K ↔ e ∈ cutEdges S) := by
  induction B using Finset.induction_on generalizing S with
  | empty =>
    refine ⟨S,?_,Iff.rfl⟩
    intro g hg hfr
    exact ⟨fun h => (occ g hg hfr h).resolve_right (by simp), fun h => h.symm ▸ hs⟩
  | @insert j B hj ih =>
    obtain ⟨hj',A,hA,he⟩ := good j (mem_insert_self _ _)
    have hB : ∀ k ∈ B, f k ≠ p ∧ ∃ A, Splits G r (f k) A ∧ e ∉ cutEdges A :=
      fun k hk => good k (mem_insert_of_mem hk)
    by_cases hx : f j ∈ cutEdges S
    swap
    · refine ih hB S hs fun g hg hfr h => (occ g hg hfr h).imp_right ?_
      rintro ⟨k,hk,rfl⟩
      exact ⟨k,(mem_insert.mp hk).resolve_left (fun h' => hx (h' ▸ h)),rfl⟩
    have hp' : p ∈ cutEdges (flip S A) := (flip_edge S A p).mpr
      (.inl ⟨hs,fun hh => hj' ((hA _ hp hpr).mp hh).symm⟩)
    have o : ∀ g ∈ G, Free r g → g ∈ cutEdges (flip S A) → g = p ∨ ∃ k ∈ B, g = f k := by
      intro g hg hfr h
      rcases (flip_edge S A g).mp h with ⟨hgs,hga⟩ | ⟨hga,hgs⟩
      · refine (occ g hg hfr hgs).imp_right ?_
        rintro ⟨k,hk,rfl⟩
        exact ⟨k,(mem_insert.mp hk).resolve_left (fun h' => hga ((hA _ hg hfr).mpr (congrArg f h'))),rfl⟩
      exact (hgs (((hA _ hg hfr).mp hga).symm ▸ hx)).elim
    obtain ⟨K,hK,hke⟩ := ih hB _ hp' o
    exact ⟨K,hK,by rw [hke,flip_edge];simp [he]⟩

end Reservations.Exterior.Proposals
#print axioms Reservations.Exterior.Proposals.sample_split
#print axioms Reservations.Exterior.Proposals.simplify_cut
