import Reservations.ProposalPlan
import Reservations.ProposalOuter
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The two root draws are outside any region avoiding the root.
The sampled tree on the other cities is simple. This lets the machine
count edges instead of deciding a reachability predicate on each draw. -/
noncomputable section
namespace Reservations.Exterior.Proposals
open Finset TSPGap RecursiveTSP.Pricing Exchange Trees Trees.Count
open scoped Classical
set_option maxHeartbeats 2900000
set_option maxRecDepth 7500
variable {n : ℕ} {T : Sample n} {a b : RootLabel n}
    {P I U V : Shore (n+1)}

private theorem connected_count {F : Finset (Edge n)} {Q : Shore n}
    (ht : IsSpanningTree n T.val) (sub : F ⊆ T.val) (hne : Q.Nonempty)
    (conn : ∀ u ∈ Q, ∀ v ∈ Q, (edgeGraph F).Reachable u v) :
    Q.card - 1 ≤ F.card := by
  obtain ⟨u,hu⟩ := hne
  have h := card_add_numComp_of_isAcyclic (sub.trans (subset_edgeFinset_of_isSpanningTree ht))
    (isAcyclic_of_subset sub (isAcyclic_edgeGraph_of_isSpanningTree ht))
  let g := (edgeGraph F).connectedComponentMk
  have cov : (insert u Qᶜ).image g = univ := by
    refine eq_univ_of_forall fun C => ?_
    obtain ⟨v,rfl⟩ := C.exists_rep
    by_cases hv : v ∈ Q
    · exact mem_image.mpr ⟨u,mem_insert_self _ _, Quot.sound (conn u hu v hv)⟩
    exact mem_image.mpr ⟨v,mem_insert_of_mem (mem_compl.mpr hv),rfl⟩
  have bound := card_image_le (s:=insert u Qᶜ) (f:=g)
  rw [cov,card_univ,card_insert_of_notMem (by simpa using hu : u ∉ Qᶜ),
    card_compl,Fintype.card_fin] at bound
  have size : Q.card ≤ n := by simpa using card_le_univ Q
  unfold numComp at h
  omega

private theorem count_inside (T : Sample n) (a b : RootLabel n) (Q : Shore n) :
    count (sampled T a b) (internalEdges (up Q)) = (internalEdges Q ∩ T.val).card := by
  have h (i : RootLabel n) : bit (internalEdges (up Q)) i = 0 :=
    ite_eq_right (root_outside Q i)
  have back : lifted (internalEdges (up Q)) = internalEdges Q := by
    ext e
    induction e using Sym2.ind with
    | _ i j =>
      simp only [lifted,mem_filter,mem_univ,true_and]
      change s(i.castSucc,j.castSucc) ∈ internalEdges (up Q) ↔ _
      rw [mem_internalEdges_pair,mem_internalEdges_pair]
      simp [up,mem_image]
  rw [counts_eq,h,h,back,times,inter_comm]
  rfl

private theorem inside_reachable {Q : Shore n} (hu : Q.Nonempty)
    (sp : Spans (sampled T a b) (up Q)) :
    ∀ u ∈ Q, ∀ v ∈ Q, (edgeGraph (internalEdges Q ∩ T.val)).Reachable u v := by
  obtain ⟨j,_⟩ := hu
  let f : Fin (n+1) → Fin n := Fin.lastCases j (fun i => i)
  have hf (i : Fin n) : f i.castSucc = i := by simp [f]
  let g := localGraph (sampled T a b) (up Q)
  let l : SimpleGraph.Hom g (edgeGraph (internalEdges Q ∩ T.val)) := ⟨f,by
    intro x y adj
    have e : s(x,y) ∈ sampled T a b ∧ s(x,y) ∈ internalEdges (up Q) := adj.1
    obtain ⟨ne,hx,hy⟩ := mem_internalEdges_pair.mp e.2
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    have diff : u ≠ v := fun eq => ne (congrArg Fin.castSucc eq)
    obtain ⟨z,hz,eq⟩ := sample_free e.1 (free_inside (away_last Q) e.2)
    have zz : z = s(u,v) := Sym2.map.injective (Fin.castSucc_injective n) eq
    subst z
    rw [hf,hf,edgeGraph_adj]
    exact ⟨mem_inter.mpr ⟨mem_internalEdges_pair.mpr ⟨diff,hu,hv⟩,hz⟩,diff⟩⟩
  intro u hu v hv
  have h := (sp u.castSucc (mem_image_of_mem _ hu) v.castSucc (mem_image_of_mem _ hv)).map l
  change (edgeGraph _).Reachable (f u.castSucc) (f v.castSucc) at h
  rwa [hf,hf] at h

theorem spans_count (hP : Fin.last n ∉ P) :
    Spans (sampled T a b) P ↔ count (sampled T a b) (internalEdges P) = P.card - 1 := by
  let Q := univ.filter fun i : Fin n => i.castSucc ∈ P
  have eq : up Q = P := by
    ext i
    induction i using Fin.lastCases with
    | last => exact iff_of_false (away_last _) hP
    | cast j => simp [up,Q,mem_image]
  rw [←eq,count_inside,show (up Q).card = Q.card from card_image_of_injective _ (Fin.castSucc_injective n)]
  by_cases h : Q.Nonempty
  · have ht := mem_treeFamily.mp T.property
    constructor
    · intro sp
      have hle := connected_count ht (inter_subset_right (s₁:=internalEdges Q)) h (inside_reachable h sp)
      have hge := card_internal_inter_add_one_le ht h
      omega
    exact fun countEq => sampled_spans T a b Q ((tree_event_card h ht).mpr countEq)
  rw [not_nonempty_iff_eq_empty.mp h]
  simp [Spans,up,show internalEdges (∅ : Shore n) = ∅ by
    ext e
    induction e using Sym2.ind with
    | _ i j => simp [mem_internalEdges_pair]]

theorem occurs_link (hP : Fin.last n ∉ P) (hI : Fin.last n ∉ I)
    (sep : Disjoint I P) (hv : V ⊆ P) :
    Occurs (sampled T a b) P I U V ↔
      Spans (sampled T a b) P ∧ Spans (sampled T a b) I ∧
      count (sampled T a b) (betweenEdges V I) = 1 ∧
      count (sampled T a b) (inner P U) = 1 ∧ count (sampled T a b) (outer P U) = 1 := by
  let D := betweenEdges V I
  have free {e} (he : e ∈ D) : Free (Fin.last n) e := by
    apply free_inside (U:=P ∪ I) (fun hh => (mem_union.mp hh).elim hP hI)
    induction e using Sym2.ind with
    | _ x y =>
      rcases mem_betweenEdges_pair.mp (between_mono hv he) with ⟨hx,hy⟩|⟨hx,hy⟩
      · exact mem_internalEdges_pair.mpr ⟨fun eq => disjoint_left.mp sep hy (eq ▸ hx),
          mem_union_left _ hx,mem_union_right _ hy⟩
      exact mem_internalEdges_pair.mpr ⟨fun eq => disjoint_left.mp sep hy (eq.symm ▸ hx),
          mem_union_right _ hy,mem_union_left _ hx⟩
  have zero (i : RootLabel n) : bit D i = 0 := by
    apply ite_eq_right
    intro hm
    have hf := free hm
    obtain ⟨j,hj⟩ := root_end i
    rw [hj] at hf
    exact mem_compl.mp (mem_internalEdges_pair.mp hf).2.1 (mem_singleton_self _)
  constructor
  · intro o
    refine ⟨o.inside,o.witness,?_,o.one,o.outerOne⟩
    change count (sampled T a b) D = 1
    rw [counts_eq,zero,zero,add_zero,add_zero,times]
    obtain ⟨e,he,hd⟩ := o.link
    obtain ⟨z,hz,rfl⟩ := sample_free he (free hd)
    refine card_eq_one.mpr ⟨z,?_⟩
    ext f
    rw [mem_singleton]
    constructor
    · intro hf
      have hff := (mem_filter.mp (mem_inter.mp hf).2).2
      exact Sym2.map.injective (Fin.castSucc_injective n)
        (unique_join (fun _ h hr => sample_split h hr) sep hP hI o.inside o.witness he
          (sampled_edge T a b (mem_inter.mp hf).1) (between_mono hv hd) (between_mono hv hff))
    rintro rfl
    exact mem_inter.mpr ⟨hz,mem_filter.mpr ⟨mem_univ _,hd⟩⟩
  · rintro ⟨hp,hi,link,one,outerOne⟩
    refine ⟨hp,hi,?_,one,outerOne⟩
    obtain ⟨e,he⟩ := Multiset.card_eq_one.mp link
    exact ⟨e,Multiset.mem_filter.mp (he.symm ▸ Multiset.mem_singleton_self _)⟩

theorem not_flipped (hP : Fin.last n ∉ P) (hI : Fin.last n ∉ I)
    (sep : Disjoint I P) (hu : U ⊆ P) (hv : V ⊆ P) (off : Disjoint U V)
    (h : Occurs (sampled T a b) P I U V) : ¬ Occurs (sampled T a b) P I V U :=
  h.asymmetric (fun _ he hf => sample_split he hf) sep hP hI hu hv off.symm

end Reservations.Exterior.Proposals
#print axioms Reservations.Exterior.Proposals.spans_count
#print axioms Reservations.Exterior.Proposals.occurs_link
#print axioms Reservations.Exterior.Proposals.not_flipped
