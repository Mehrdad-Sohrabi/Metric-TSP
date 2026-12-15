import RecursiveTSP.PeakBundle

/-! The remaining active labels above a unique separating bundle. -/
noncomputable section
namespace RecursiveTSP.Classification.PeakLayout
open TSPGap Finset Price Retention Geometry Exterior TerminalReference CleanLabels Classical

variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ} {r : RootEdge n}
  {B : Bundles c x} {links : ∀ h : ↥B.family, Link x r h.val}
  {S U P V : Shore n} {g : ↥B.family}

def rem (links : ∀ h : ↥B.family, Link x r h.val) (g : ↥B.family) (E : Labels n) (V : Shore n) :=
  (active links V \ (g.val ∩ cutEdges V)) \ E

theorem rem_ancestor (l : PeakLayout links P S U) (hg : l.sep = {g})
    (he : S ∪ U = (links g).A ∨ S ∪ U = (links g).B) (hv : V = S ∨ V = U)
    {e : Sym2 (Fin n)} (hi : e ∈ rem links g (betweenEdges U S \ interface P S) V) :
    ∃ k : ↥B.family, e ∈ k.val ∧
      (links g).A ∪ (links g).B ⊆ (links k).U ∪ (links k).V ∧
      (V ⊆ (links k).U ∨ V ⊆ (links k).V) := by
  obtain ⟨hi,hout⟩ := mem_sdiff.mp hi
  obtain ⟨ha,hg'⟩ := mem_sdiff.mp hi
  obtain ⟨hc,k,hk,-⟩ := mem_filter.mp ha
  have hn : k ∉ l.sep := by
    rw [hg,mem_singleton]
    intro he
    exact hg' (mem_inter.mpr ⟨he ▸ hk,hc⟩)
  have hh : (k.val ∩ active links S).Nonempty ∨ (k.val ∩ active links U).Nonempty := by
    rcases hv with rfl | rfl
    · exact .inl ⟨e,mem_inter.mpr ⟨hk,ha⟩⟩
    · exact .inr ⟨e,mem_inter.mpr ⟨hk,ha⟩⟩
  have hinc : V ⊆ (links g).A ∪ (links g).B := by
    have hsub : V ⊆ S ∪ U := hv.elim (fun h => h.symm ▸ subset_union_left)
      (fun h => h.symm ▸ subset_union_right)
    exact hsub.trans (he.elim (fun h => h.subset.trans subset_union_left)
      (fun h => h.subset.trans subset_union_right))
  rcases l.above g (by rw [hg]; exact mem_singleton_self _) k hn hh with (h|h) | h
  · have hb := h.trans (links k).left.inside
    exact ⟨k,hk,hb.trans subset_union_left,.inl (hinc.trans hb)⟩
  · have hb := h.trans (links k).right.inside
    exact ⟨k,hk,hb.trans subset_union_right,.inr (hinc.trans hb)⟩
  · have hm : e ∈ active links S ∪ active links U := by
      rcases hv with rfl | rfl
      · exact mem_union.mpr (.inl ha)
      · exact mem_union.mpr (.inr ha)
    exact (hout (h (mem_inter.mpr ⟨hk,hm⟩))).elim

end RecursiveTSP.Classification.PeakLayout
