import RecursiveTSP.Splits
import RecursiveTSP.CleanLink

/-! The chain classification and existence of a reference witness pair
for every nonterminal. The optional rank tests can be added separately. -/
noncomputable section
namespace RecursiveTSP.Classification
open Finset TSPGap Geometry Retention
variable {n : ℕ} {x c : Sym2 (Fin n) → ℝ} {r : RootEdge n}
    {d : Price.Grid c x} {S P Q U V : Shore n} {B : Bundles c x}
    {links : ∀ h : ↥B.family, Link x r h.val}

def Same (P S Q : Shore n) : Prop := P ∩ S = P ∩ Q

theorem split_chain (hx : x ∈ subtourLP n) (h : SplitWitness r S P)
    (hP : cutSum x P ≤ 2.017) (hs : Small x r S) (hq : Small x r Q)
    (he : Same P S Q) : S ⊆ Q ∨ Q ⊆ S := by
  have hd : Disjoint (P ∩ S) (P \ S) := disjoint_left.mpr fun _ hu hv =>
    (mem_sdiff.mp hv).2 (mem_inter.mp hu).2
  refine separator_chain hx h.second h.first hd ?_
    ⟨inter_subset_right,disjoint_left.mpr (fun _ h1 h2 => (mem_sdiff.mp h2).2 h1),
      hs.avoids.1,hs.mass⟩ ⟨?_,?_,hq.avoids.1,hq.mass⟩
  · rw [union_comm,sdiff_union_inter]; exact hP
  · exact (show P ∩ S = P ∩ Q from he).subset.trans inter_subset_right
  · exact disjoint_left.mpr fun _ h1 h2 =>
      (mem_sdiff.mp h2).2 (mem_inter.mp ((show P ∩ S = P ∩ Q from he).symm.subset (mem_inter.mpr
        ⟨(mem_sdiff.mp h2).1,h1⟩))).2

/-- Extend a split along a strictly increasing chain of shores. -/
theorem extending (hs : Small x r S) (hp : SplitWitness r S P) (hP : cutSum x P ≤ 2.017)
    (hq : Small x r Q) (he : Same P S Q) (h : S ⊂ Q) :
    ∃ w : Witnesses x r S, w.D₁ = P ∧ w.D₂ = Q := by
  have hd : Disjoint (P \ S) (Q \ S) := by
    refine disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp ha).2 ?_
    exact (mem_inter.mp ((show P ∩ S = P ∩ Q from he).symm.subset (mem_inter.mpr
        ⟨(mem_sdiff.mp ha).1,(mem_sdiff.mp hb).1⟩))).2
  have h₂ : SplitWitness r S Q := ⟨sdiff_nonempty.mpr h.2,
    by rw [inter_eq_right.mpr h.1]; exact hs.nonempty,hq.avoids⟩
  exact ⟨⟨P,Q,∅,hs.avoids,hs.mass,hp,h₂,disjoint_interfaces hd,
    by linarith only [hP,hq.mass],by simp,by norm_num⟩,rfl,rfl⟩

def Separates {h : Labels n} (l : Link x r h) (S : Shore n) : Prop :=
  (l.A ⊆ S ∧ Disjoint S l.B) ∨ (l.B ⊆ S ∧ Disjoint S l.A)

theorem separates_split {h : Labels n} {l : Link x r h} (ha : Separates l S) :
    SplitWitness r S (l.A ∪ l.B) := by
  have av : AvoidsRootEdge r (l.A ∪ l.B) :=
    l.avoid.mono (union_subset_union l.left.inside l.right.inside)
  obtain ⟨a,ha'⟩ := l.marked.left
  obtain ⟨b,hb'⟩ := l.marked.right
  rcases ha with ⟨hi,hd⟩ | ⟨hi,hd⟩
  · exact ⟨⟨b,mem_sdiff.mpr ⟨mem_union_right _ hb',fun hs => disjoint_left.mp hd hs hb'⟩⟩,
      ⟨a,mem_inter.mpr ⟨mem_union_left _ ha',hi ha'⟩⟩,av⟩
  exact ⟨⟨a,mem_sdiff.mpr ⟨mem_union_left _ ha',fun hs => disjoint_left.mp hd hs ha'⟩⟩,
      ⟨b,mem_inter.mpr ⟨mem_union_right _ hb',hi hb'⟩⟩,av⟩

def CanExtend (x : Sym2 (Fin n) → ℝ) (r : RootEdge n) (P S : Shore n) : Prop :=
  ∃ Q, Small x r Q ∧ Same P S Q ∧ S ⊂ Q

structure Terminal (d : Price.Grid c x) (r : RootEdge n) {B : Bundles c x}
    (links : ∀ h : ↥B.family, Link x r h.val) (S P : Shore n) : Prop where
  small : Small x r S
  split : Minimal d r S P
  unique : ∀ Q, Minimal d r S Q → Q = P
  last : ¬ CanExtend x r P S
  maxBundle : ∀ h, Separates (links h) S →
    ¬ CanExtend x r ((links h).A ∪ (links h).B) S

theorem classify (hx : x ∈ subtourLP n) (h₁ : x r.edge = 1) (hs : Small x r S)
    (d : Price.Grid c x) (links : ∀ h : ↥B.family, Link x r h.val) :
    (∃ P, Terminal d r links S P) ∨ Nonempty (Witnesses x r S) := by
  by_cases h : ∃ j, Separates (links j) S ∧
      CanExtend x r ((links j).A ∪ (links j).B) S
  · obtain ⟨j,hj,Q,hq,he,hlt⟩ := h
    obtain ⟨w,-⟩ := extending hs (separates_split hj) (links j).marked.joint hq he hlt
    exact Or.inr ⟨w⟩
  obtain ⟨P,hp⟩ := hs.exists_minimal d
  by_cases ha : CanExtend x r P S
  · obtain ⟨Q,hq,he,hlt⟩ := ha
    obtain ⟨w,-⟩ := extending hs hp.split
      (by linarith only [(node_bounds hx h₁ hp.node).2]) hq he hlt
    exact Or.inr ⟨w⟩
  by_cases hu : ∀ Q, Minimal d r S Q → Q = P
  · exact .inl ⟨P,hs,hp,hu,ha,fun j hj he => h ⟨j,hj,he⟩⟩
  push Not at hu
  obtain ⟨Q,hq,hne⟩ := hu
  exact .inr (hq.witnesses hp hne hs hx h₁)

theorem Terminal.equal (hs : Terminal d r links S P) (hq : Terminal d r links Q P)
    (hx : x ∈ subtourLP n) (h₁ : x r.edge = 1) (he : Same P S Q) : S = Q := by
  rcases split_chain hx hs.split.split (by linarith [(node_bounds hx h₁ hs.split.node).2])
    hs.small hq.small he with h | h
  · exact Subset.antisymm h (by_contra fun hn => hs.last ⟨Q,hq.small,he,⟨h,hn⟩⟩)
  · exact Subset.antisymm (by_contra fun hn => hq.last ⟨S,hs.small,Eq.symm he,⟨h,hn⟩⟩) h

private theorem extremal_last {A B : Shore n} (hs : Small x r S)
    (hi : A ⊆ S) (hd : Disjoint S B) (hb : B.Nonempty) (hbv : AvoidsRootEdge r B)
    (he : Extremal x r.u₀ A B U) (hav : AvoidsRootEdge r U)
    (hlast : ¬CanExtend x r (A ∪ B) S) : S = U := by
  have h := he.largest _ ⟨hi,hd,hs.avoids.1,hs.mass⟩
  refine Subset.antisymm h (by_contra fun hn => ?_)
  rcases he.same_or_small with hh | hh
  · exact hn (hh.symm ▸ hi)
  have hne : U ≠ top r := by
    intro ht
    obtain ⟨b,hb'⟩ := hb
    apply disjoint_left.mp he.outside _ hb'
    rw [ht]
    exact sub_top.mpr hbv hb'
  apply hlast
  refine ⟨U,⟨hs.nonempty.mono h,hav,hne,hh⟩,?_,⟨h,hn⟩⟩
  apply Subset.antisymm (inter_subset_inter_left h)
  intro i hi'
  rcases mem_inter.mp hi' with ⟨h1,h2⟩
  refine mem_inter.mpr ⟨h1,?_⟩
  exact (mem_union.mp h1).elim (fun a => hi a) (fun b => (disjoint_left.mp he.outside h2 b).elim)

theorem Terminal.extremal (hs : Terminal d r links S P) (h : ↥B.family)
    (hh : Separates (links h) S) : S = (links h).U ∨ S = (links h).V := by
  have hl := hs.maxBundle h hh
  have hu := (links h).avoid.mono subset_union_left
  have hv := (links h).avoid.mono subset_union_right
  rcases hh with ⟨hi,hd⟩ | ⟨hi,hd⟩
  · exact Or.inl (extremal_last hs.small hi hd (links h).marked.right
      (hv.mono (links h).right.inside) (links h).left hu hl)
  rw [union_comm] at hl
  exact Or.inr (extremal_last hs.small hi hd (links h).marked.left
      (hu.mono (links h).left.inside) (links h).right hv hl)

theorem split_of_cross {h : Labels n} (l : Link x r h) (hh : h ⊆ cutEdges S) :
    Separates l S := by
  have cross (a) (ha : a ∈ l.A) (b) (hb : b ∈ l.B) :
      (a ∈ S ∧ b ∉ S) ∨ (b ∈ S ∧ a ∉ S) :=
    mem_cutEdges_pair.mp (hh (l.label.symm ▸
      (mem_betweenEdges_pair.mpr (Or.inl ⟨ha,hb⟩) : s(a,b) ∈ betweenEdges l.A l.B)))
  obtain ⟨a,ha⟩ := l.marked.left
  obtain ⟨b,hb⟩ := l.marked.right
  rcases cross a ha b hb with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact .inl ⟨fun u hu => ((cross u hu b hb).resolve_right fun h => h2 h.1).1,
      disjoint_left.mpr fun v hv hy => ((cross a ha v hy).resolve_right fun h => h.2 h1).2 hv⟩
  · exact .inr ⟨fun v hv => ((cross a ha v hv).resolve_left fun h => h2 h.1).1,
      disjoint_left.mpr fun u hu hy => ((cross u hy b hb).resolve_left fun h => h.2 h1).2 hu⟩

private theorem one_child {A B : Shore n} {i : ℤ}
    (hp : Minimal d r S P) (hc : c r.edge = 0) (h : d.Selected r.u₀ i A B)
    {u v : Fin n} (hu : u ∈ A) (hv : v ∈ B) (hu' : u ∈ P) (hv' : v ∈ P) :
    A ⊂ P ∧ (A ⊆ S ∨ Disjoint A S) := by
  have hn : A ∈ (hierarchy d r).nodes := mem_insert_of_mem (mem_filter.mpr
    ⟨h.node,sub_top.mpr ⟨h.cuts.root₁,h.left.avoids h.cuts.root₁ hc⟩⟩)
  have hnot : ¬ P ⊆ A := fun h' => disjoint_left.mp h.cuts.sep (h' hv') hv
  have hs : A ⊂ P := ⟨((hierarchy d r).nested _ hn _ hp.node).resolve_right
    (fun h' => h'.elim hnot fun hd => disjoint_left.mp hd hu hu'),hnot⟩
  exact ⟨hs,hp.whole hn hs⟩

theorem Minimal.all_or_none (hp : Minimal d r S P) (hc : c r.edge = 0)
    {A B : Shore n} {i : ℤ} (h : d.Selected r.u₀ i A B)
    {e : Sym2 (Fin n)} (he : e ∈ betweenEdges A B) (hm : e ∈ interface P S) :
    betweenEdges A B ⊆ interface P S := by
  obtain ⟨u,hu,v,hv,rfl⟩ := (mem_filter.mp he).2
  have huv := mem_betweenEdges_pair.mp hm
  have hu' : u ∈ P := huv.elim (fun a => (mem_sdiff.mp a.1).1) (fun a => (mem_inter.mp a.2).1)
  have hv' : v ∈ P := huv.elim (fun a => (mem_inter.mp a.2).1) (fun a => (mem_sdiff.mp a.1).1)
  obtain ⟨ha,ha'⟩ := one_child hp hc h hu hv hu' hv'
  obtain ⟨hb,hb'⟩ := one_child hp hc h.flip hv hu hv' hu'
  intro f hf
  obtain ⟨a,aa,b,bb,rfl⟩ := (mem_filter.mp hf).2
  rcases huv with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · have hn := ha'.resolve_left (fun hs => (mem_sdiff.mp h1).2 (hs hu))
    have hy := hb'.resolve_right (fun hs => disjoint_left.mp hs hv (mem_inter.mp h2).2)
    exact mem_betweenEdges_pair.mpr (.inl ⟨mem_sdiff.mpr ⟨ha.1 aa,disjoint_left.mp hn aa⟩,
      mem_inter.mpr ⟨hb.1 bb,hy bb⟩⟩)
  · have hn := hb'.resolve_left (fun hs => (mem_sdiff.mp h1).2 (hs hv))
    have hy := ha'.resolve_right (fun hs => disjoint_left.mp hs hu (mem_inter.mp h2).2)
    exact mem_betweenEdges_pair.mpr (.inr ⟨mem_sdiff.mpr ⟨hb.1 bb,disjoint_left.mp hn bb⟩,
      mem_inter.mpr ⟨ha.1 aa,hy aa⟩⟩)

end RecursiveTSP.Classification
