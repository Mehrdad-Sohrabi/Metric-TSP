import RecursiveTSP.LinkSelection
import RecursiveTSP.PartnerRouting

/-! Which marked labels can contribute at a terminal? -/
noncomputable section
namespace RecursiveTSP.Classification
open TSPGap Finset Price Retention Geometry Exterior TerminalReference CleanLabels Classical

variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ} {r : RootEdge n}
  {B : Bundles c x} {d : Grid c x} {μ : TreeDist n (r.restrict x)}
  {links : ∀ h : ↥B.family, Link x r h.val}
  {S P Q A : Shore n} {e : Sym2 (Fin n)}

structure Actual (d : Grid c x) {B : Bundles c x} {r : RootEdge n}
    (links : ∀ h : ↥B.family, Link x r h.val) : Prop where
  hx : x ∈ subtourLP n
  h₁ : x r.edge = 1
  h₀ : c r.edge = 0
  selected : ∀ h, ∃ i, d.Selected r.u₀ i (links h).A (links h).B

theorem Actual.nodes (a : Actual d links) (h : ↥B.family) :
    (links h).A ∈ (hierarchy d r).nodes ∧ (links h).B ∈ (hierarchy d r).nodes := by
  obtain ⟨i,hi⟩ := a.selected h
  exact ⟨mem_insert_of_mem (mem_filter.mpr ⟨hi.node,sub_top.mpr
    ((links h).avoid.mono ((links h).left.inside.trans subset_union_left))⟩),
    mem_insert_of_mem (mem_filter.mpr ⟨hi.flip.node,sub_top.mpr
    ((links h).avoid.mono ((links h).right.inside.trans subset_union_right))⟩)⟩

theorem minimal_below (hQ : Q ∈ (hierarchy d r).nodes) (hs : SplitWitness r S Q) :
    ∃ U, Minimal d r S U ∧ U ⊆ Q := by
  let F := (hierarchy d r).nodes.filter (fun X => X ⊆ Q ∧ SplitWitness r S X)
  have hn : Q ∈ F := mem_filter.mpr ⟨hQ,Subset.rfl,hs⟩
  obtain ⟨U,hU,hm⟩ := exists_min_image F card ⟨Q,hn⟩
  obtain ⟨h1,h2,h3⟩ := mem_filter.mp hU
  exact ⟨U,⟨h1,h3,fun X hX hlt hh =>
    not_lt.mpr (hm X (mem_filter.mpr ⟨hX,hlt.1.trans h2,hh⟩)) (card_lt_card hlt)⟩,h2⟩

theorem Terminal.contains (s : Terminal d r links S P) (a : Actual d links)
    (hQ : Q ∈ (hierarchy d r).nodes) (h1 : (Q \ S).Nonempty) (h2 : (Q ∩ S).Nonempty) :
    P ⊆ Q := by
  obtain ⟨U,hu,hs⟩ := minimal_below hQ ⟨h1,h2,(node_bounds a.hx a.h₁ hQ).1⟩
  rw [s.unique _ hu] at hs
  exact hs

/-- A bundle contributes only if S splits one of its children. -/
theorem Terminal.touch (s : Terminal d r links S P) (a : Actual d links)
    (h : ↥B.family) (he : e ∈ h.val) (hc : e ∈ cutEdges S)
    (hn : ¬Separates (links h) S) :
    P ⊆ (links h).A ∨ P ⊆ (links h).B := by
  have hl := a.nodes h
  by_contra! hnot
  have both {Q : Shore n} (hq : Q ∈ (hierarchy d r).nodes) (hnq : ¬P ⊆ Q) :
      Q ⊆ S ∨ Disjoint S Q := by
    by_cases hi : Q ⊆ S
    · exact .inl hi
    exact .inr (disjoint_left.mpr fun u hs hu =>
      hnq (s.contains a hq (sdiff_nonempty.mpr hi) ⟨u,mem_inter.mpr ⟨hu,hs⟩⟩))
  rw [(links h).label] at he
  obtain ⟨u,hu,v,hv,rfl⟩ := (mem_filter.mp he).2
  rcases both hl.1 hnot.1 with h1 | h1 <;> rcases both hl.2 hnot.2 with h2 | h2
  · rcases mem_cutEdges_pair.mp hc with h3 | h3
    · exact h3.2 (h2 hv)
    exact h3.2 (h1 hu)
  · exact hn (.inl ⟨h1,h2⟩)
  · exact hn (.inr ⟨h2,h1⟩)
  · rcases mem_cutEdges_pair.mp hc with h3 | h3
    · exact disjoint_left.mp h1 h3.1 hu
    exact disjoint_left.mp h2 h3.1 hv

def active (links : ∀ h : ↥B.family, Link x r h.val) (S : Shore n) : Labels n :=
  (cutEdges S).filter (fun e => ∃ h, e ∈ h.val ∧ ¬Separates (links h) S)

def regular (links : ∀ h : ↥B.family, Link x r h.val) (S : Shore n) : Labels n :=
  (active links S).filter (fun e => ∀ h, e ∈ h.val → S ⊆ (links h).A ∨ S ⊆ (links h).B)

def unusual (links : ∀ h : ↥B.family, Link x r h.val) (S : Shore n) : Labels n :=
  active links S \ regular links S

theorem regular_good (links : ∀ h : ↥B.family, Link x r h.val) (S : Shore n) :
    nonexceptional links S (regular links S) := by
  intro e he h hh
  exact ((mem_filter.mp he).2 h hh).imp (fun a => a.trans (links h).left.inside)
    (fun b => b.trans (links h).right.inside)

theorem regular_union (links : ∀ h : ↥B.family, Link x r h.val) (S : Shore n) :
    regular links S ∪ unusual links S = active links S :=
  union_sdiff_of_subset (filter_subset _ _)

theorem active_info (h : e ∈ active links S) :
    e ∈ cutEdges S ∧ e ∈ B.marked ∧ ∀ j : ↥B.family, e ∈ j.val → ¬Separates (links j) S := by
  obtain ⟨hc,j,hj,hs⟩ := mem_filter.mp h
  refine ⟨hc,mem_biUnion.mpr ⟨j.val,j.property,hj⟩,fun k hk => ?_⟩
  have hkj : k = j := by
    apply Subtype.ext
    by_contra hh
    exact disjoint_left.mp (B.disjoint k.property j.property hh) hk hj
  exact hkj.symm ▸ hs

theorem Terminal.active_subset (s : Terminal d r links S P) (a : Actual d links) :
    active links S ⊆ cutEdges S \ interface P S := by
  intro e he
  obtain ⟨hc,j,hj,hs⟩ := mem_filter.mp he
  obtain ⟨i,hi⟩ := a.selected j
  refine mem_sdiff.mpr ⟨hc,fun hf => hs (split_of_cross _ ?_)⟩
  rw [(links j).label] at hj ⊢
  exact (s.split.all_or_none a.h₀ hi hj hf).trans (interface_subset P S)

theorem Terminal.full_charge (s : Terminal d r links S P)
    (laws : ∀ h, BoundaryLaw μ (links h).data) (hx : x ∈ subtourLP n)
    {T : Labels n} (hT : μ.prob T ≠ 0) :
    charge links laws hx S (cutEdges S) T = charge links laws hx S (active links S) T := by
  unfold charge
  split
  case isFalse => rfl
  rename_i ho
  symm
  refine sum_subset (filter_subset _ _) fun e he hn => ?_
  by_cases hm : e ∈ B.marked
  · obtain ⟨H,hH,heH⟩ := mem_biUnion.mp hm
    let j : ↥B.family := ⟨H,hH⟩
    have ht : Separates (links j) S :=
      by_contra fun hf => hn (mem_filter.mpr ⟨he,j,heH,hf⟩)
    have hs := s.extremal j ht
    have he' : e ∈ j.val := heH
    rw [cleanDiscount,failed_on links laws hx j e he',Acceptance.discount,
      ite_eq_left (show e ∈ B.marked from mem_biUnion.mpr ⟨H,hH,heH⟩),
      acceptance,Acceptance.ofPlans_on_bundle hx _ j e he', ← mul_sub, plans]
    apply mul_eq_zero_of_right
    by_cases hcl : PairPlan.Clean (links j).A (links j).B (links j).U (links j).V T
    · rw [PairPlan.dirty,ite_eq_left hcl,sub_zero]
      by_contra ha
      have ht' := ((laws j).plan hx).clean_even hx hT ha (links j).sep rfl
        sdiff_subset sdiff_subset hcl
      have h2 : (cutEdges S ∩ T).card = 2 :=
        hs.elim (fun e => e.symm ▸ ht'.1) (fun e => e.symm ▸ ht'.2)
      rw [inter_comm,h2,Nat.odd_iff] at ho
      omega
    simp [PairPlan.dirty,hcl]
  simp [cleanDiscount,failedDiscount,Acceptance.discount,hm]

end RecursiveTSP.Classification
