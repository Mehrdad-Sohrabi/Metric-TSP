import RecursiveTSP.LargerSplit

/-!
# The three types of nonterminal split

Prefer an extendible bundle cut, then an extendible minimal split.
A marked label on the latter would itself give a bundle extension.
When both extensions fail, every bundle crossed on either minimal
interface must attain one of its two extremal shores.
-/
noncomputable section
namespace RecursiveTSP.Classification
open Finset TSPGap Price Geometry Retention Classical

variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ} {r : RootEdge n}
  {B : Bundles c x} {d : Grid c x} {links : ∀ h : ↥B.family, Link x r h.val}
  {S P Q A C U : Shore n} {F : Labels n}

theorem same_mono (he : Same P S Q) (ha : A ⊆ P) : Same A S Q := by
  have hh : A ∩ P = A := inter_eq_left.mpr ha
  unfold Same at he ⊢
  rw [← hh,inter_assoc,he,← inter_assoc]

theorem separate_inter (hi : A ⊆ S) (hd : Disjoint S C) :
    (A ∪ C) ∩ S = A ∧ (A ∪ C) \ S = C := by
  constructor
  · ext i
    have hhi : i ∈ A → i ∈ S := fun hh => hi hh
    have hhd : i ∈ S → i ∈ C → False := fun h k => disjoint_left.mp hd h k
    simp only [mem_inter,mem_union]
    tauto
  ext i
  have hhi : i ∈ A → i ∈ S := fun hh => hi hh
  have hhd : i ∈ S → i ∈ C → False := fun h k => disjoint_left.mp hd h k
  simp only [mem_sdiff,mem_union]
  tauto

theorem Separates.interface_eq {l : Link x r F} (h : Separates l S) :
    interface (l.A ∪ l.B) S = F := by
  refine Eq.trans ?_ l.label.symm
  rcases h with ⟨hi,hd⟩ | ⟨hi,hd⟩
  · rw [interface,(separate_inter hi hd).1,(separate_inter hi hd).2,flip_between l.A l.B]
  rw [union_comm,interface,(separate_inter hi hd).1,(separate_inter hi hd).2]

theorem Minimal.marked_part (hp : Minimal d r S P) (a : Actual d links)
    {h : ↥B.family} {e : Sym2 (Fin n)} (he : e ∈ h.val) (hj : e ∈ interface P S) :
    Separates (links h) S ∧ (links h).A ∪ (links h).B ⊆ P := by
  obtain ⟨i,hi⟩ := a.selected h
  have hall := hp.all_or_none a.h₀ hi ((links h).label.subset he) hj
  refine ⟨split_of_cross _ ((links h).label.subset.trans (hall.trans (interface_subset _ _))),?_⟩
  have ends {u v : Fin n} (hu : u ∈ (links h).A) (hv : v ∈ (links h).B) :
      u ∈ P ∧ v ∈ P :=
    (mem_internalEdges_pair.mp (interface_internal P S
      (hall (mem_betweenEdges_pair.mpr (.inl ⟨hu,hv⟩))))).2
  obtain ⟨u,hu⟩ := (links h).marked.left
  obtain ⟨v,hv⟩ := (links h).marked.right
  exact union_subset (fun _ h' => (ends h' hv).1) (fun _ h' => (ends hu h').2)

private theorem last_side (hs : Small x r S) (hi : A ⊆ S) (hd : Disjoint S C)
    (hc : C.Nonempty) (hca : AvoidsRootEdge r C)
    (hu : Extremal x r.u₀ A C U) (hav : AvoidsRootEdge r U)
    (hl : ¬CanExtend x r (A ∪ C) S) : S = U := by
  have hsub := hu.largest _ ⟨hi,hd,hs.avoids.1,hs.mass⟩
  refine Subset.antisymm hsub (by_contra fun hn => hl ⟨U,?_,?_,⟨hsub,hn⟩⟩)
  · refine ⟨hs.nonempty.mono hsub,hav,?_,hu.same_or_small.resolve_left
      (fun he => hn (he.symm ▸ hi))⟩
    obtain ⟨v,hv⟩ := hc
    exact fun he => disjoint_left.mp hu.outside
      (he.symm ▸ sub_top.mpr hca hv) hv
  exact (separate_inter hi hd).1.trans (separate_inter hu.inside hu.outside).1.symm

theorem Separates.last {l : Link x r F} (h : Separates l S) (hs : Small x r S)
    (hl : ¬CanExtend x r (l.A ∪ l.B) S) : S = l.U ∨ S = l.V := by
  have hu := l.avoid.mono subset_union_left
  have hv := l.avoid.mono subset_union_right
  rcases h with ⟨hi,hd⟩ | ⟨hi,hd⟩
  · exact .inl (last_side hs hi hd l.marked.right (hv.mono l.right.inside) l.left hu hl)
  rw [union_comm] at hl
  exact .inr (last_side hs hi hd l.marked.left (hu.mono l.left.inside) l.right hv hl)

theorem Actual.three_cases (a : Actual d links) (hs : Small x r S)
    (hn : ¬∃ P, Terminal d r links S P) :
    (∃ Q, Small x r Q ∧ S ⊂ Q ∧ ∃ D, SplitWitness r S D ∧ Same D S Q ∧
      ((∃ h, D = (links h).A ∪ (links h).B ∧ Separates (links h) S ∧ interface D S = h.val) ∨
       (cutSum x D ≤ 2.003 ∧ Disjoint (interface D S) B.marked))) ∨
    (∃ P Q, Minimal d r S P ∧ Minimal d r S Q ∧ P ≠ Q ∧
      ∀ h : ↥B.family, ∀ e ∈ h.val, e ∈ interface P S ∪ interface Q S →
        S = (links h).U ∨ S = (links h).V) := by
  by_cases h : ∃ j, Separates (links j) S ∧
      CanExtend x r ((links j).A ∪ (links j).B) S
  · obtain ⟨j,hj,Q,hq,he,hlt⟩ := h
    exact .inl ⟨Q,hq,hlt,_,separates_split hj,he,.inl ⟨j,rfl,hj,hj.interface_eq⟩⟩
  have last (j) (hj : Separates (links j) S) :
      ¬CanExtend x r ((links j).A ∪ (links j).B) S := fun he => h ⟨j,hj,he⟩
  obtain ⟨P,hp⟩ := hs.exists_minimal d
  by_cases hP : CanExtend x r P S
  · obtain ⟨Q,hq,he,hlt⟩ := hP
    refine .inl ⟨Q,hq,hlt,P,hp.split,he,.inr ⟨(node_bounds a.hx a.h₁ hp.node).2,?_⟩⟩
    refine disjoint_left.mpr fun e he' hm => ?_
    obtain ⟨H,hH,hh⟩ := mem_biUnion.mp hm
    let j : ↥B.family := ⟨H,hH⟩
    obtain ⟨ht,hsub⟩ := hp.marked_part a (h := j) hh he'
    exact last _ ht ⟨Q,hq,same_mono he hsub,hlt⟩
  have hne : ¬∀ Q, Minimal d r S Q → Q = P :=
    fun hh => hn ⟨P,hs,hp,hh,hP,last⟩
  push Not at hne
  obtain ⟨Q,hq,hne⟩ := hne
  refine .inr ⟨P,Q,hp,hq,hne.symm,?_⟩
  intro j e he he'
  have ht : Separates (links j) S := (mem_union.mp he').elim
    (fun hh => (hp.marked_part a he hh).1) (fun hh => (hq.marked_part a he hh).1)
  exact ht.last hs (last _ ht)

end RecursiveTSP.Classification
