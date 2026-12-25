import RecursiveTSP.Link
import RecursiveTSP.Witness

/-!
# Small shores and minimal splits
Remove both copies of the split root from the top. A positive price forces
the copies onto the same side, so every relevant cut can be oriented here.
The two types of chains lead to the three choices of witness sets.
-/
noncomputable section
namespace RecursiveTSP.Classification
open Finset TSPGap Retention Geometry

variable {n : ℕ} {x c : Sym2 (Fin n) → ℝ} {r : RootEdge n}
  {S P Q U V A B : Shore n} {d : Price.Grid c x}

def top (r : RootEdge n) : Shore n := ({r.u₀} ∪ {r.v₀} : Shore n)ᶜ

theorem sub_top : S ⊆ top r ↔ AvoidsRootEdge r S := by
  simp only [top,subset_compl_iff_disjoint_right, disjoint_union_right, disjoint_singleton_right,
    AvoidsRootEdge]

theorem top_mass (hx : x ∈ subtourLP n) (h : x r.edge = 1) : cutSum x (top r) = 2 := by
  have hd : Disjoint ({r.u₀} : Shore n) {r.v₀} := by simp [r.ne]
  have he := cutSum_add_cutSum_of_disjoint x hd
  have hh : pairSum x {r.u₀} {r.v₀} = 1 := by simpa [pairSum,RootEdge.edge] using h
  rw [top,cutSum_compl]
  linarith [hx.2.1 r.u₀,hx.2.1 r.v₀]

theorem orient {O : Shore n} {p : Shore n → ℝ} (hp : CutPacking c O p)
    (h₀ : c r.edge = 0) (he : Even O.card) (hs : p S ≠ 0) :
    ∃ D : Shore n, (D = S ∨ D = Sᶜ) ∧ D.Nonempty ∧ AvoidsRootEdge r D := by
  have ho := hp.odd S hs
  have hf : r.edge ∉ cutEdges S := fun h => hs (hp.zero_of_free h h₀)
  have ha : r.u₀ ∈ S ↔ r.v₀ ∈ S :=
    ⟨fun h => by_contra fun hh => hf (mem_cutEdges_pair.mpr (Or.inl ⟨h,hh⟩)),
     fun h => by_contra fun hh => hf (mem_cutEdges_pair.mpr (Or.inr ⟨h,hh⟩))⟩
  by_cases hu : r.u₀ ∈ S
  · refine ⟨Sᶜ,.inr rfl,?_,by simp [hu],by simp [ha.mp hu]⟩
    by_contra h
    have hs' : S = univ := by
      apply eq_univ_of_forall
      exact fun i => by_contra fun hi => h ⟨i,mem_compl.mpr hi⟩
    rw [hs',univ_inter] at ho
    exact (Nat.not_odd_iff_even.mpr he) ho
  refine ⟨S,.inl rfl,?_,hu,mt ha.mpr hu⟩
  by_contra h
  rw [not_nonempty_iff_eq_empty.mp h,empty_inter,card_empty,Nat.odd_iff] at ho
  omega

/-- Filter the price hierarchy to shores avoiding both copies and give it
the top consisting of all original nonroot vertices. -/
def hierarchy (d : Price.Grid c x) (r : RootEdge n) : LaminarTree n where
  nodes := insert (top r) ((d.hierarchy r.u₀).nodes.filter (fun P => P ⊆ top r))
  nested := by
    intro A ha B hb
    rcases mem_insert.mp ha with rfl | ha
    · rcases mem_insert.mp hb with rfl | hb
      · exact .inl Subset.rfl
      exact .inr (.inl (mem_filter.mp hb).2)
    rcases mem_insert.mp hb with rfl | hb
    · exact .inl (mem_filter.mp ha).2
    exact (d.hierarchy r.u₀).nested _ (mem_filter.mp ha).1 _ (mem_filter.mp hb).1

theorem node_bounds (hx : x ∈ subtourLP n) (h₁ : x r.edge = 1)
    (hp : P ∈ (hierarchy d r).nodes) : AvoidsRootEdge r P ∧ cutSum x P ≤ 2.003 := by
  rcases mem_insert.mp hp with h | h
  · rw [h,top_mass hx h₁]
    exact ⟨sub_top.mp Subset.rfl,by norm_num⟩
  exact ⟨sub_top.mp (mem_filter.mp h).2, Price.Grid.small_node hx (mem_filter.mp h).1⟩

structure Small (x : Sym2 (Fin n) → ℝ) (r : RootEdge n) (S : Shore n) : Prop where
  nonempty : S.Nonempty
  avoids : AvoidsRootEdge r S
  below : S ≠ top r
  mass : cutSum x S ≤ 2.00025

structure Minimal (d : Price.Grid c x) (r : RootEdge n) (S P : Shore n) : Prop where
  node : P ∈ (hierarchy d r).nodes
  split : SplitWitness r S P
  minimal : ∀ Q ∈ (hierarchy d r).nodes, Q ⊂ P → ¬SplitWitness r S Q

theorem Small.exists_minimal (hs : Small x r S) (d : Price.Grid c x) :
    ∃ P, Minimal d r S P := by
  classical
  let C := (hierarchy d r).nodes.filter (SplitWitness r S)
  have ht := sub_top.mpr hs.avoids
  have htop : top r ∈ C := mem_filter.mpr ⟨mem_insert_self _ _,
    sdiff_nonempty.mpr (fun hh => hs.below (Subset.antisymm ht hh)),
    by rw [inter_eq_right.mpr ht]; exact hs.nonempty,sub_top.mp Subset.rfl⟩
  obtain ⟨P,hp,hle⟩ := exists_min_image C card ⟨_,htop⟩
  exact ⟨P,(mem_filter.mp hp).1,(mem_filter.mp hp).2,fun Q hq hlt hw =>
    not_lt.mpr (hle Q (mem_filter.mpr ⟨hq,hw⟩)) (card_lt_card hlt)⟩

theorem Minimal.disjoint (hp : Minimal d r S P) (hq : Minimal d r S Q) (hne : P ≠ Q) :
    Disjoint P Q := by
  rcases (hierarchy d r).nested _ hp.node _ hq.node with h | h | h
  · exact (hq.minimal _ hp.node (Finset.ssubset_iff_subset_ne.mpr ⟨h,hne⟩) hp.split).elim
  · exact (hp.minimal _ hq.node (Finset.ssubset_iff_subset_ne.mpr ⟨h,hne.symm⟩) hq.split).elim
  exact h

theorem Minimal.mass (hp : Minimal d r S P) (hx : x ∈ subtourLP n) (h₁ : x r.edge = 1) :
    0.9985 ≤ ∑ e ∈ interface P S, x e := by
  linarith only [hp.split.interface_mass hx,(node_bounds hx h₁ hp.node).2]

theorem Minimal.whole (hp : Minimal d r S P) (hQ : Q ∈ (hierarchy d r).nodes)
    (h : Q ⊂ P) : Q ⊆ S ∨ Disjoint Q S := by
  by_cases hi : Q ⊆ S
  · exact Or.inl hi
  right
  refine disjoint_left.mpr fun u hu hs =>
    hp.minimal Q hQ h ⟨sdiff_nonempty.mpr hi,⟨u,mem_inter.mpr ⟨hu,hs⟩⟩,
      hp.split.avoid.mono h.1⟩

theorem disjoint_interfaces (hd : Disjoint (P \ S) (Q \ S)) :
    Disjoint (interface P S) (interface Q S) := by
  refine disjoint_left.mpr fun e he hf => ?_
  obtain ⟨u,hu,v,hv,rfl⟩ := (mem_filter.mp he).2
  rcases mem_betweenEdges_pair.mp hf with ⟨hq,_⟩ | ⟨hq,_⟩
  · exact disjoint_left.mp hd hu hq
  exact (mem_sdiff.mp hq).2 (mem_inter.mp hv).2

theorem Minimal.witnesses (hp : Minimal d r S P) (hq : Minimal d r S Q) (hne : P ≠ Q)
    (hs : Small x r S) (hx : x ∈ subtourLP n) (h₁ : x r.edge = 1) :
    Nonempty (Witnesses x r S) := by
  refine ⟨⟨P,Q,∅,hs.avoids,hs.mass,hp.split,hq.split,
      disjoint_interfaces ((hp.disjoint hq hne).mono sdiff_subset sdiff_subset),
      ?_,by simp,by norm_num⟩⟩
  linarith only [(node_bounds hx h₁ hp.node).2, (node_bounds hx h₁ hq.node).2]

end RecursiveTSP.Classification
