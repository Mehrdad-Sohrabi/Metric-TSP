import RecursiveTSP.PeakLayout
import RecursiveTSP.MarkedTerminal

/-! If the one-shore estimates do not suffice, every substantial subset
of the union cut meets a contributing label. This handles both the
separated-bundle and unmarked-boundary alternatives at once. -/
noncomputable section
namespace RecursiveTSP.Classification
open TSPGap Finset Price Retention Geometry Exterior TerminalReference CleanLabels Classical
variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ} {r : RootEdge n}
  {B : Bundles c x} {d : Grid c x} {μ : TreeDist n (r.restrict x)}
  {links : ∀ h : ↥B.family, Link x r h.val}
  {S U V P Q D : Shore n} {F G : Labels n} {e : Sym2 (Fin n)}

theorem easy_peak (s : Terminal d r links S P) (t : Terminal d r links U P)
    (a : Actual d links)
    (he : (∑ e ∈ active links S, x e) + (∑ e ∈ active links U, x e) ≤ 1.0135)
    (laws : ∀ j, BoundaryLaw μ (links j).data) :
    ∃ w, Charges.TerminalCases w ∧ μ.expect
      (fun T => max (pay links laws a.hx S T) (pay links laws a.hx U T)) ≤ beta*0.115*w := by
  let l := ∑ e ∈ active links S, x e
  let b := ∑ e ∈ active links U, x e
  refine ⟨0.63*(l+b) + 2*0.00325,.inr (.inl ⟨l,b,?_,le_rfl⟩),
    (max_pay links laws _ _ _).trans ((add_le_add (s.mean a laws) (t.mean a laws)).trans ?_)⟩
  · change l + b ≤ _ at he
    linarith only [he]
  · unfold l b; exact le_of_eq (by ring)

structure Contest (d : Grid c x) (links : ∀ h : ↥B.family, Link x r h.val)
    (P S U : Shore n) : Prop where
  a : Actual d links
  s : Terminal d r links S P
  t : Terminal d r links U P
  part : P ∩ U = P \ S
  high : 1.0135 < (∑ e ∈ active links S, x e) + ∑ e ∈ active links U, x e

namespace Contest
variable (z : Contest d links P S U)

include z in
theorem disj : Disjoint S U := (opposite_disjoint z.s z.t z.a z.part).symm

include z in
theorem cover : P ⊆ S ∪ U := by
  intro u hu
  by_cases h : u ∈ S
  · exact mem_union_left _ h
  have hi : u ∈ P ∩ U := by rw [z.part]; exact mem_sdiff.mpr ⟨hu,h⟩
  exact mem_union_right _ (mem_inter.mp hi).2

include z in
theorem boundary (hf : F ⊆ cutEdges (S ∪ U)) :
    F ⊆ ((cutEdges S \ interface P S) ∪ (cutEdges U \ interface P U)) := by
  intro e he
  have hc := hf he
  obtain ⟨i,hi,j,hj,rfl⟩ := mem_cutEdges_iff'.mp hc
  have hn : j ∉ P := fun h => hj (z.cover h)
  rw [mem_union] at hi
  rcases hi with h | h
  · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_cutEdges_pair.mpr
      (.inl ⟨h,fun h' => hj (mem_union_left _ h')⟩),
      fun he => hn (interface_ends he j (by simp))⟩)
  · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_cutEdges_pair.mpr
      (.inl ⟨h,fun h' => hj (mem_union_right _ h')⟩),
      fun he => hn (interface_ends he j (by simp))⟩)

theorem space_bound (a : Actual d links) (s : Terminal d r links S P) :
    (∑ e ∈ cutEdges S \ interface P S, x e) ≤ 1.00175 := by
  have h1 := sum_sdiff (f := x) (interface_subset P S)
  rw [← cutSum] at h1
  linarith only [s.split.mass a.hx a.h₁,h1,s.small.mass]

theorem union_le (hx : x ∈ subtourLP n) (F G : Labels n) :
    (∑ e ∈ F ∪ G, x e) ≤ (∑ e ∈ F, x e) + ∑ e ∈ G, x e := by
  have hh : (∑ e ∈ F ∪ G, x e) + (∑ e ∈ F ∩ G, x e) =
    (∑ e ∈ F, x e) + ∑ e ∈ G, x e := sum_union_inter
  exact (le_add_of_nonneg_right (sum_nonneg fun e _ => hx.1 e)).trans_eq hh

include z in
theorem hits (hf : F ⊆ cutEdges (S ∪ U)) (hm : 0.99 ≤ ∑ e ∈ F, x e) :
    (F ∩ (active links S ∪ active links U)).Nonempty := by
  by_contra hn
  let L := cutEdges S \ interface P S
  let R := cutEdges U \ interface P U
  have sub : F ⊆ (L \ active links S) ∪ (R \ active links U) := by
    intro e he
    rcases mem_union.mp (z.boundary hf he) with h|h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨h,fun hh =>
        hn ⟨e,mem_inter.mpr ⟨he,mem_union_left _ hh⟩⟩⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨h,fun hh =>
      hn ⟨e,mem_inter.mpr ⟨he,mem_union_right _ hh⟩⟩⟩)
  have hh := hm.trans ((sum_lower z.a.hx sub).trans (union_le z.a.hx _ _))
  unfold L R at hh
  linarith only [hh,sum_sdiff (f := x) (z.s.active_subset z.a),sum_sdiff (f := x)
    (z.t.active_subset z.a),z.high,space_bound z.a z.s,space_bound z.a z.t]

theorem active_child (a : Actual d links) (s : Terminal d r links S P)
    (t : Terminal d r links U P) (g : ↥B.family) (hg : g.val ⊆ cutEdges (S ∪ U))
    (he : e ∈ g.val) (hc : e ∈ active links S) :
    (P ⊆ (links g).A ∧ (links g).A ⊆ S ∪ U) ∨
    (P ⊆ (links g).B ∧ (links g).B ⊆ S ∪ U) := by
  have h := s.touch a g he (active_info hc).1 ((active_info hc).2.2 g he)
  obtain ⟨u,hu⟩ := t.split.split.second
  rcases split_of_cross (links g) hg with ⟨ha,hb⟩ | ⟨hb,ha⟩
  · refine .inl ⟨h.resolve_right (fun hh => ?_),ha⟩
    exact disjoint_left.mp hb (mem_union_right _ (mem_inter.mp hu).2) (hh (mem_inter.mp hu).1)
  · refine .inr ⟨h.resolve_left (fun hh => ?_),hb⟩
    exact disjoint_left.mp ha (mem_union_right _ (mem_inter.mp hu).2) (hh (mem_inter.mp hu).1)

include z in
theorem touch (g : ↥B.family) (hg : g.val ⊆ cutEdges (S ∪ U)) :
    (P ⊆ (links g).A ∧ (links g).A ⊆ S ∪ U) ∨
    (P ⊆ (links g).B ∧ (links g).B ⊆ S ∪ U) := by
  obtain ⟨e,he⟩ := z.hits hg (by linarith only [B.mass _ g.property])
  obtain ⟨h1,h2⟩ := mem_inter.mp he
  rcases mem_union.mp h2 with h2|h2
  · exact active_child z.a z.s z.t g hg h1 h2
  rw [union_comm] at hg ⊢
  exact active_child z.a z.t z.s g hg h1 h2

theorem touches_live (s : Terminal d r links S P) (g : ↥B.family)
    (ht : P ⊆ (links g).A ∨ P ⊆ (links g).B) : g.val ∩ cutEdges S ⊆ active links S := by
  intro e he
  obtain ⟨i,hi⟩ := s.split.split.first
  obtain ⟨j,hj⟩ := s.split.split.second
  refine mem_filter.mpr ⟨(mem_inter.mp he).2,g,(mem_inter.mp he).1,fun hs => ?_⟩
  rcases ht with ht | ht <;> rcases hs with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact (mem_sdiff.mp hi).2 (h1 (ht (mem_sdiff.mp hi).1))
  · exact disjoint_left.mp h2 (mem_inter.mp hj).2 (ht (mem_inter.mp hj).1)
  · exact disjoint_left.mp h2 (mem_inter.mp hj).2 (ht (mem_inter.mp hj).1)
  · exact (mem_sdiff.mp hi).2 (h1 (ht (mem_sdiff.mp hi).1))

end Contest
end RecursiveTSP.Classification
