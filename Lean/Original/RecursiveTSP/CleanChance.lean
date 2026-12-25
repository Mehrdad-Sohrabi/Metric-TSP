import RecursiveTSP.SideMass
import RecursiveTSP.ReferenceTree

/-! Clean accepted outcomes force all three ranks of the marked bundle. -/
noncomputable section
namespace RecursiveTSP.Link
open TSPGap Finset Retention Exterior Classical

variable {n : ℕ} {x : Sym2 (Fin n) → ℝ} {r : RootEdge n} {G : Labels n}
  {μ : TreeDist n (r.restrict x)} (g : Link x r G) (K : BoundaryLaw μ g.data)
  (hx : x ∈ subtourLP n) {T : Labels n}

def cleanChance (T : Labels n) :=
  (K.plan hx).chance hx T - (K.plan hx).dirty hx g.A g.B g.U g.V T

theorem cleanChance_bounds (T : Labels n) :
    0 ≤ g.cleanChance K hx T ∧ g.cleanChance K hx T ≤ (K.plan hx).chance hx T := by
  have h := (K.plan hx).dirty_bounds hx g.A g.B g.U g.V T
  exact ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩

theorem cleanChance_ne (hc : g.cleanChance K hx T ≠ 0) :
    PairPlan.Clean g.A g.B g.U g.V T ∧ (K.plan hx).chance hx T ≠ 0 := by
  by_cases h : PairPlan.Clean g.A g.B g.U g.V T
  · exact ⟨h,by simpa only [cleanChance,PairPlan.dirty,ite_eq_left h,sub_zero] using hc⟩
  simp [cleanChance,PairPlan.dirty,h] at hc

theorem clean_success (ht : μ.prob T ≠ 0) (hc : g.cleanChance K hx T ≠ 0) : g.success T := by
  obtain ⟨⟨hu,hv,hw⟩,_⟩ := g.cleanChance_ne K hx hc
  have h := μ.support_spanningTree _ ht
  have hA : g.U ∩ (g.A ∪ g.B) = g.A := by
    ext u
    rw [mem_inter,mem_union]
    exact ⟨fun ha => ha.2.resolve_right (disjoint_left.mp g.left.outside ha.1),
      fun ha => ⟨g.left.inside ha,.inl ha⟩⟩
  have hB : g.V ∩ (g.A ∪ g.B) = g.B := by
    ext u
    rw [mem_inter,mem_union]
    exact ⟨fun hb => hb.2.resolve_left (disjoint_left.mp g.right.outside hb.1),
      fun hb => ⟨g.right.inside hb,.inr hb⟩⟩
  have ha := hu.inter hw h (by rw [hA]; exact g.marked.left)
  have hb := hv.inter hw h (by rw [hB]; exact g.marked.right)
  exact ⟨h,hA ▸ ha,hB ▸ hb,hw⟩

end RecursiveTSP.Link
