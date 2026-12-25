import RecursiveTSP.Assembly
import RecursiveTSP.Classification

/-! The support of a complete bipartite graph recovers both nonempty
parts, up to interchanging the parts. Hence every choice of the extremal
data remembers the original price cells. -/
noncomputable section
namespace RecursiveTSP
open TSPGap Finset Price
variable {n : ℕ} {A B U V : Shore n} {a b : Fin n}
    {c x : Sym2 (Fin n) → ℝ} {T : Labels n} {r : RootEdge n}
    {hx : x ∈ subtourLP n} {d : Grid c x}

theorem recover_left (hd : Disjoint A B) (hu : Disjoint U V)
    (he : betweenEdges A B = betweenEdges U V) (hb : b ∈ B) (hv : b ∈ V) :
    A = U := by
  have h1 : b ∉ A := fun ha => disjoint_left.mp hd ha hb
  have h2 : b ∉ U := fun ha => disjoint_left.mp hu ha hv
  ext i
  have heq := congrArg (fun E => s(i,b) ∈ E) he
  simpa only [mem_betweenEdges_pair,hb,hv,h1,h2,and_true,false_and,or_false,eq_iff_iff] using heq

theorem recover_pair (hd : Disjoint A B) (hu : Disjoint U V)
    (he : betweenEdges A B = betweenEdges U V) (hA : A.Nonempty) (hB : B.Nonempty) :
    (A = U ∧ B = V) ∨ (A = V ∧ B = U) := by
  obtain ⟨a,ha⟩ := hA
  obtain ⟨b,hb⟩ := hB
  have hm : s(a,b) ∈ betweenEdges U V :=
    he ▸ mem_betweenEdges_pair.mpr (Or.inl ⟨ha,hb⟩)
  rcases mem_betweenEdges_pair.mp hm with ⟨u,v⟩ | ⟨u,v⟩
  · exact .inl ⟨recover_left hd hu he hb v, recover_left hd.symm hu.symm
      (by rw [LaminarTree.between_swap A B,he,LaminarTree.between_swap U V]) ha u⟩
  exact .inr ⟨recover_left hd hu.symm (by rw [LaminarTree.between_swap U V,he]) hb u,
    recover_left hd.symm hu (by rw [LaminarTree.between_swap A B,he]) ha v⟩

theorem GridAccounts.links_selected (a : GridAccounts c x T d hx r.u₀) (ht : Twin x r)
    (h₁ : x r.edge = 1) (h₀ : c r.edge = 0) (h : ↥a.family) :
    ∃ i, d.Selected r.u₀ i (a.links ht h₁ h₀ h).A (a.links ht h₁ h₀ h).B := by
  let l := a.links ht h₁ h₀ h
  obtain ⟨U,V,hs,he⟩ := a.chosen h h.property
  refine ⟨a.level h, ?_⟩
  change d.Selected r.u₀ _ l.A l.B
  rcases recover_pair l.marked.sep hs.cuts.sep (l.label.symm.trans he)
      l.marked.left l.marked.right with ⟨a1,a2⟩ | ⟨a1,a2⟩
  · rw [a1,a2]; exact hs
  · rw [a1,a2]; exact hs.flip

end RecursiveTSP
