import RecursiveTSP.PartnerRouting
import RecursiveTSP.CleanSplit

/-!
# Tree edges crossing a small shore inside an extremal side

The exclusion rule removes every accepted exterior edge at the small
shore. At most one edge can go to the opposite side, and this edge
must be present when the small shore contains the marked child.
-/

noncomputable section
namespace RecursiveTSP.Link
open TSPGap Finset Exterior Geometry

variable {n : ℕ} {x : Sym2 (Fin n) → ℝ} {r : RootEdge n} {h : Labels n}
  {μ : TreeDist n (r.restrict x)} {S A U V : Shore n} {T : Labels n}

theorem cleanPart (l : Link x r h) (K : BoundaryLaw μ l.data) (hx : x ∈ subtourLP n)
    (hT : μ.prob T ≠ 0) (ha : (K.plan hx).chance hx T ≠ 0)
    (hc : PairPlan.Clean l.A l.B l.U l.V T) (hs : Classification.Small x r S)
    (hor : (A = l.A ∧ U = l.U ∧ V = l.V) ∨ (A = l.B ∧ U = l.V ∧ V = l.U))
    (hsub : S ⊂ U) (hm : 0.991375 ≤ pairSum x S V) :
    T ∩ cutEdges S ⊆ betweenEdges S (U \ S) ∪ betweenEdges S V ∧
    (betweenEdges S V ∩ T).card ≤ 1 ∧
    (A ⊆ S → (betweenEdges S V ∩ T).card = 1) := by
  have he : Exclusion x A U V S := ⟨hs.nonempty,hsub,Or.inr ⟨hs.mass,hm⟩⟩
  have hc' : l.cleanChance K hx T ≠ 0 := by
    simpa only [cleanChance,PairPlan.dirty,ite_eq_left hc,sub_zero] using ha
  have hhit := l.success_one (l.clean_success K hx hT hc')
  have hcross : betweenEdges U V ∩ T = h ∩ T := by
    rcases hor with ⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩
    · exact l.clean_core K hx hT hc'
    rw [LaminarTree.between_swap]
    exact l.clean_core K hx hT hc'
  have hle : (betweenEdges S V ∩ T).card ≤ 1 := by
    rw [← hhit,← hcross]
    apply card_le_card (inter_subset_inter_right ?_)
    intro e hf
    obtain ⟨a,ha,b,hb,rfl⟩ := (mem_filter.mp hf).2
    exact mem_betweenEdges_pair.mpr (.inl ⟨hsub.1 ha,hb⟩)
  refine ⟨?_,hle,?_⟩
  · intro e heT
    obtain ⟨ht,hcut⟩ := mem_inter.mp heT
    obtain ⟨a,has,b,hbs,rfl⟩ := mem_cutEdges_iff''.mp hcut
    by_cases hbu : b ∈ U
    · exact mem_union_left _ (mem_betweenEdges_pair.mpr
        (.inl ⟨has,mem_sdiff.mpr ⟨hbu,mem_compl.mp hbs⟩⟩))
    by_cases hbv : b ∈ V
    · exact mem_union_right _ (mem_betweenEdges_pair.mpr (.inl ⟨has,hbv⟩))
    have hn : s(a,b) ∈ banned x A U V := mem_banned.mpr
      ⟨S,he,mem_betweenEdges_pair.mpr (.inl ⟨has,mem_compl.mpr fun h =>
        (mem_union.mp h).elim hbu hbv⟩)⟩
    have hd : s(a,b) ∈ exclusions x l.A l.B l.U l.V := by
      rcases hor with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
      · exact mem_union_left _ hn
      · exact mem_union_right _ hn
    obtain ⟨i,j,hij⟩ := (K.plan hx).supported hx ha
    have hp : T ∩ cutEdges (l.U ∪ l.V) = {i.val,j.val} := hij.2
    have hf : s(a,b) ∈ ({i.val,j.val} : Labels n) :=
      hp ▸ mem_inter.mpr ⟨ht,l.data.subset hd⟩
    rw [mem_insert,mem_singleton] at hf
    exact (hf.elim (fun h => (mem_sdiff.mp i.property).2 (h ▸ hd))
      (fun h => (mem_sdiff.mp j.property).2 (h ▸ hd))).elim
  · intro hA
    refine le_antisymm hle ?_
    rw [← hhit]
    apply card_le_card (inter_subset_inter_right ?_)
    intro e he'
    obtain ⟨a,h₁,b,h₂,rfl⟩ := (mem_filter.mp (l.label ▸ he' : e ∈ betweenEdges l.A l.B)).2
    rcases hor with ⟨rfl,_,rfl⟩ | ⟨rfl,_,rfl⟩
    · exact mem_betweenEdges_pair.mpr (.inl ⟨hA h₁,l.right.inside h₂⟩)
    · exact mem_betweenEdges_pair.mpr (.inr ⟨hA h₂,l.left.inside h₁⟩)

end RecursiveTSP.Link
