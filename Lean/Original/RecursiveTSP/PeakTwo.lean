import RecursiveTSP.PeakBundle

/-! Two separated bundles leave less than 0.021 mass on the two cuts. -/

noncomputable section
namespace RecursiveTSP.Classification.PeakLayout
open TSPGap Finset Price Retention Geometry Exterior TerminalReference CleanLabels Classical

variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ} {r : RootEdge n}
  {B : Bundles c x} {d : Grid c x} {μ : TreeDist n (r.restrict x)}
  {links : ∀ h : ↥B.family, Link x r h.val}
  {S U P : Shore n} {g k : ↥B.family} {D E T : Labels n}
  (laws : ∀ h, BoundaryLaw μ (links h).data)

private theorem both_mass (l : PeakLayout links P S U) (hg : g ∈ l.sep) (hx : x ∈ subtourLP n) :
    1-0.017/2 ≤ (∑ e ∈ g.val ∩ cutEdges S, x e) + ∑ e ∈ g.val ∩ cutEdges U, x e := by
  have hs : g.val ⊆ (g.val ∩ cutEdges S) ∪ (g.val ∩ cutEdges U) := by
    intro e he
    obtain ⟨_,a,ha,b,hb,rfl⟩ := mem_filter.mp (l.cross g hg he)
    rw [mem_union] at ha
    simp only [mem_compl,mem_union] at hb
    exact ha.elim (fun h => mem_union_left _ (mem_inter.mpr ⟨he,mem_cutEdges_pair.mpr
      (.inl ⟨h,fun h' => hb (.inl h')⟩)⟩)) (fun h => mem_union_right _ (mem_inter.mpr
      ⟨he,mem_cutEdges_pair.mpr (.inl ⟨h,fun h' => hb (.inr h')⟩)⟩))
  have hl : 0.9915 ≤ ∑ e ∈ g.val, x e := by
    rw [(links g).label,sum_betweenEdges x (links g).marked.sep]
    exact (links g).marked.mass hx
  rw [← sum_union_inter]
  linarith only [sum_lower hx hs,hl,sum_nonneg
    (s := g.val ∩ cutEdges S ∩ (g.val ∩ cutEdges U)) fun e _ => hx.1 e]

private theorem residual_sum (s : Terminal d r links S P) (a : Actual d links)
    (hg : g.val ∩ cutEdges S ⊆ active links S) (hk : k.val ∩ cutEdges S ⊆ active links S)
    (hd : Disjoint g.val k.val) :
    (∑ e ∈ active links S \ ((g.val ∩ cutEdges S) ∪ (k.val ∩ cutEdges S)), x e) +
      ((∑ e ∈ g.val ∩ cutEdges S, x e) + ∑ e ∈ k.val ∩ cutEdges S, x e) ≤ 1.00175 := by
  rw [← sum_union (hd.mono inter_subset_left inter_subset_left),sum_sdiff (union_subset hg hk)]
  exact s.mass a

private theorem split_two (s : Terminal d r links S P) (a : Actual d links)
    (hT : μ.prob T ≠ 0) (hg : g.val ∩ cutEdges S ⊆ active links S)
    (hk : k.val ∩ cutEdges S ⊆ active links S) (hd : Disjoint g.val k.val) :
    pay links laws a.hx S T =
      charge links laws a.hx S (g.val ∩ cutEdges S) T +
      charge links laws a.hx S (k.val ∩ cutEdges S) T +
      charge links laws a.hx S
        (active links S \ ((g.val ∩ cutEdges S) ∪ (k.val ∩ cutEdges S))) T := by
  rw [pay,s.full_charge laws a.hx hT,← add_charge laws a.hx S
    (hd.mono inter_subset_left inter_subset_left),
    ← add_charge laws a.hx S disjoint_sdiff_self_right,union_sdiff_of_subset (union_subset hg hk)]

theorem two (s : Terminal d r links S P) (t : Terminal d r links U P)
    (a : Actual d links) (h : P ∩ U = P \ S) (l : PeakLayout links P S U)
    (hg : g ∈ l.sep) (hk : k ∈ l.sep) (hne : g ≠ k)
    (he : ∀ j ∈ l.sep, S ∪ U = (links j).A ∨ S ∪ U = (links j).B) :
    Goal laws a.hx S U := by
  obtain ⟨w,hw,hgw⟩ := oriented_either laws s t a h l hg (he _ hg)
  obtain ⟨v,hv,hkv⟩ := oriented_either laws s t a h l hk (he _ hk)
  let D (S : Shore n) := active links S \ ((g.val ∩ cutEdges S) ∪ (k.val ∩ cutEdges S))
  have hd := B.disjoint g.property k.property (fun h' => hne (Subtype.ext h'))
  have hm : (∑ e ∈ D S, x e) + ∑ e ∈ D U, x e ≤ 2*1.00175 - 2*(1-0.017/2) := by
    have h₁ := residual_sum s a (l.live g hg).1 (l.live k hk).1 hd
    have h₂ := residual_sum t a (l.live g hg).2 (l.live k hk).2 hd
    unfold D
    linarith only [h₁,h₂,l.both_mass hg a.hx,l.both_mass hk a.hx]
  have hh : μ.expect (fun T => max (pay links laws a.hx S T) (pay links laws a.hx U T)) ≤
      μ.expect (fun T => joint laws a.hx S U g T + joint laws a.hx S U k T +
        (charge links laws a.hx S (D S) T + charge links laws a.hx U (D U) T)) := by
    apply avg_mono
    intro T hT
    rw [split_two laws s a hT (l.live g hg).1 (l.live k hk).1 hd,
      split_two laws t a hT (l.live g hg).2 (l.live k hk).2 hd]
    apply max_le
    · exact add_le_add (add_le_add (le_max_left _ _) (le_max_left _ _))
        (le_add_of_nonneg_right (charge_nonneg links laws a.hx U (D U) T))
    exact add_le_add (add_le_add (le_max_right _ _) (le_max_right _ _))
      (le_add_of_nonneg_left (charge_nonneg links laws a.hx S (D S) T))
  rw [μ.expect_add,μ.expect_add,μ.expect_add] at hh
  refine ⟨_,.inr (.inr (.inr (.inl ⟨w,v,hw,hv,le_rfl⟩))),?_⟩
  rw [mul_add,mul_add]
  apply hh.trans
  apply add_le_add (add_le_add hgw hkv)
  refine le_trans (add_le_add (exceptional_mean links laws a.hx S (D S))
    (exceptional_mean links laws a.hx U (D U))) ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left hm (mul_nonneg beta_pos.le (by norm_num))

end RecursiveTSP.Classification.PeakLayout
