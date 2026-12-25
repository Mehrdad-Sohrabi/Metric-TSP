import RecursiveTSP.ThreeCases
import RecursiveTSP.PartnerFamilies

/-!
# Connectivity tests for the first two nonterminal cases

Besides the two witnesses we test the chosen node and both extremal
shores of each marked interface. Repeated sets are tested only once.
-/
noncomputable section
namespace RecursiveTSP.Classification
open Finset TSPGap Price Geometry Retention Classical

variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ} {r : RootEdge n}
  {B : Bundles c x} {d : Grid c x} {links : ∀ h : ↥B.family, Link x r h.val}
  {S D Q K : Shore n} {F H : Labels n}

private def GoodTests (r : RootEdge n) (E : Finset (Shore n)) :=
  ∀ W ∈ E, W.Nonempty ∧ AvoidsRootEdge r W

private theorem GoodTests.nonneg {E : Finset (Shore n)} (h : GoodTests r E)
    (hx : x ∈ subtourLP n) {W : Shore n} (hw : W ∈ E) :
    0 ≤ cutSum x W - 2 :=
  sub_nonneg.mpr (hx.2.2 _ (h W hw).1 (fun he => (h W hw).2.1 (he.symm ▸ mem_univ _)))

private theorem GoodTests.union {E E' : Finset (Shore n)} (h : GoodTests r E)
    (h' : GoodTests r E') : GoodTests r (E ∪ E') :=
  fun W hw => (mem_union.mp hw).elim (h W) (h' W)

private theorem GoodTests.join {E E' : Finset (Shore n)} (h : GoodTests r E)
    (hx : x ∈ subtourLP n) :
    (∑ V ∈ E ∪ E', (cutSum x V - 2)) ≤ (∑ V ∈ E, (cutSum x V - 2)) +
      ∑ V ∈ E', (cutSum x V - 2) := by
  have hn : 0 ≤ ∑ V ∈ E ∩ E', (cutSum x V - 2) :=
    sum_nonneg fun _ hv => h.nonneg hx (mem_inter.mp hv).1
  exact (le_add_of_nonneg_right hn).trans_eq sum_union_inter

private theorem side_tests (a : Actual d links)
    (hm : Disjoint F B.marked ∨ ∃ h : ↥B.family, F ⊆ h.val) :
    ∃ E : Finset (Shore n), GoodTests r E ∧
      (∑ V ∈ E, (cutSum x V - 2)) ≤ 2 * 0.003 ∧
      ∀ h : ↥B.family, ∀ e ∈ h.val, e ∈ F → (links h).U ∈ E ∧ (links h).V ∈ E := by
  rcases hm with hu | ⟨h,hm⟩
  · refine ⟨∅,by simp [GoodTests],by norm_num,?_⟩
    intro h e he hf
    exact (disjoint_left.mp hu hf (mem_biUnion.mpr ⟨h.val,h.property,he⟩)).elim
  let l := links h
  have hU : GoodTests r {l.U} := by
    intro W hw
    rw [mem_singleton.mp hw]
    exact ⟨l.marked.left.mono l.left.inside,l.avoid.mono subset_union_left⟩
  have hV : GoodTests r {l.V} := by
    intro W hw
    rw [mem_singleton.mp hw]
    exact ⟨l.marked.right.mono l.right.inside,l.avoid.mono subset_union_right⟩
  refine ⟨_,hU.union hV,(hU.join a.hx).trans ?_,?_⟩
  · rw [sum_singleton,sum_singleton]
    linarith only [l.left.bound l.marked,l.right.bound l.marked.flip]
  intro j e he hf
  have hh : j = h := by
    apply Subtype.ext
    exact by_contra fun hn => disjoint_left.mp (B.disjoint j.property h.property hn) he (hm hf)
  rw [hh]
  exact ⟨mem_union_left _ (mem_singleton_self _), mem_union_right _ (mem_singleton_self _)⟩

theorem Actual.larger_witness (a : Actual d links) (hs : Small x r S) (hq : Small x r Q)
    (hlt : S ⊂ Q) (hd : SplitWitness r S D) (he : Same D S Q)
    (hD : (∃ h, D = (links h).A ∪ (links h).B ∧ Separates (links h) S ∧ interface D S = h.val) ∨
      (cutSum x D ≤ 2.003 ∧ Disjoint (interface D S) B.marked))
    (ha : AvoidsRootEdge r K) (hk : cutSum x K ≤ 2.017) (hw : SplitWitness r S (Q ∩ K))
    (ht : Disjoint (interface (Q ∩ K) S) B.marked ∨
       ∃ h : ↥B.family, interface (Q ∩ K) S ⊆ h.val ∧
         (S ⊆ (links h).U ∨ S ⊆ (links h).V)) :
    ∃ w : Witnesses x r S, w.D₁ = D ∧ w.D₂ = Q ∧ K ∈ w.extraSets ∧
      ∀ h : ↥B.family, ∀ e ∈ h.val, e ∈ interface D S ∪ interface (Q ∩ K) S →
        (links h).U ∈ w.extraSets ∧ (links h).V ∈ w.extraSets := by
  have hb : cutSum x D ≤ 2.017 := by
    rcases hD with ⟨h,rfl,_⟩ | ⟨h,_⟩
    · exact (links h).marked.joint
    linarith only [h]
  have hm : Disjoint (interface D S) B.marked ∨ ∃ h : ↥B.family, interface D S ⊆ h.val := by
    rcases hD with ⟨h,_,_,hh⟩ | ⟨_,h⟩
    · exact .inr ⟨h,hh.subset⟩
    exact .inl h
  obtain ⟨E₁,h₁,hb₁,hh₁⟩ := side_tests a hm
  obtain ⟨E₂,h₂,hb₂,hh₂⟩ := side_tests a (ht.imp_right (fun ⟨h,hh,_⟩ => ⟨h,hh⟩))
  have h₀ : GoodTests r {K} := by
    intro W hW
    rw [mem_singleton.mp hW]
    exact ⟨hw.nonempty.mono inter_subset_right,ha⟩
  obtain ⟨w,hD₁,hD₂⟩ := extending hs hd hb hq he hlt
  let E := {K} ∪ (E₁ ∪ E₂)
  have hbudget : (∑ V ∈ E, (cutSum x V - 2)) ≤ 0.017 + 4 * 0.003 := by
    refine (h₀.join a.hx).trans ?_
    rw [sum_singleton]
    linarith only [hk,hb₁,hb₂,h₁.join (E' := E₂) a.hx]
  let w' := {w with extraSets := E, extraTests := h₀.union (h₁.union h₂), extraBudget := hbudget}
  refine ⟨w',hD₁,hD₂,mem_union_left _ (mem_singleton_self _),?_⟩
  intro h e he hf
  have hE : (links h).U ∈ E₁ ∪ E₂ ∧ (links h).V ∈ E₁ ∪ E₂ := by
    rcases mem_union.mp hf with hf | hf
    · exact (hh₁ h e he hf).imp (mem_union_left _) (mem_union_left _)
    exact (hh₂ h e he hf).imp (mem_union_right _) (mem_union_right _)
  exact hE.imp (mem_union_right _) (mem_union_right _)

end RecursiveTSP.Classification

namespace RecursiveTSP.Retention
open Finset TSPGap
variable {n : ℕ} {x : Sym2 (Fin n) → ℝ} {r : RootEdge n}
  {S K : Shore n} {R : Labels n}

theorem Witnesses.retained_full {w : Witnesses x r S} (hw : w.retain R) (hk : K ∈ w.extraSets) :
    full K R := Classical.byContradiction fun h => hw.2.2 ⟨K,hk,h⟩

theorem interface_mono {A D : Shore n} (h : A ⊆ D) : interface A S ⊆ interface D S := by
  rw [interface_eq,interface_eq]
  exact inter_subset_inter_right (internalEdges_mono h)

/-- Connectivity of the tested set locates the unique reference edge
on the smaller marked or unmarked interface. -/
theorem Pairing.first_in_inter (p : Pairing x r R) (hk : full K R)
    (hw : SplitWitness r p.S (p.D ∩ K)) : p.f ∈ interface (p.D ∩ K) p.S := by
  have hh := p.inside.inter hk p.tree hw.nonempty
  obtain ⟨e,he⟩ := card_pos.mp (hw.cross p.tree hh)
  have hm : e ∈ interface p.D p.S ∩ R := inter_subset_inter_right
    (interface_mono inter_subset_left) he
  rw [p.edge_unique,mem_singleton] at hm
  exact hm ▸ (mem_inter.mp he).1

end RecursiveTSP.Retention
