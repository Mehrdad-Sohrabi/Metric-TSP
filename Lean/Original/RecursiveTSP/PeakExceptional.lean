import RecursiveTSP.PeakLayout
import RecursiveTSP.SideBounds
import RecursiveTSP.CleanWeight
import RecursiveTSP.MarkedTerminal

/-! The exceptional case of the two-terminal peak inequality. -/
noncomputable section
namespace RecursiveTSP.Classification
open TSPGap Finset Price Retention Geometry Exterior TerminalReference CleanLabels Classical

variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ} {r : RootEdge n}
  {B : Bundles c x} {d : Grid c x} {μ : TreeDist n (r.restrict x)}
  {links : ∀ h : ↥B.family, Link x r h.val} {S U P W : Shore n}

private theorem bad_cut (s : Terminal d r links S P) (a : Actual d links)
    {g : ↥B.family} (h : P ⊆ W) (hw : W = (links g).A ∨ W = (links g).B)
    (hl : g.val ∩ cutEdges S ⊆ active links S) (hne : ¬S ⊆ W) :
    0.9885 * (links g).side μ S ≤ 0.003+0.00025 := by
  refine ((links g).side_mass μ a.hx S).1.trans ((sum_lower a.hx ?_).trans (s.bad_bound a))
  intro e he
  refine mem_sdiff.mpr ⟨hl he,fun hr => ?_⟩
  obtain ⟨u,hu⟩ := s.split.split.second
  obtain ⟨hu,hs⟩ := mem_inter.mp hu
  have hh := (mem_filter.mp hr).2 g (mem_inter.mp he).1
  rcases hw with rfl | rfl
  · exact hne (hh.resolve_right fun hi => disjoint_left.mp (links g).marked.sep (h hu) (hi hs))
  · exact hne (hh.resolve_left fun hi => disjoint_left.mp (links g).marked.sep (hi hs) (h hu))

private theorem exposed_side (s : Terminal d r links S P) (a : Actual d links)
    (laws : ∀ j, BoundaryLaw μ (links j).data) {g : ↥B.family}
    (hp : P ⊆ W) (hw : W = (links g).A ∨ W = (links g).B)
    (hl : g.val ∩ cutEdges S ⊆ active links S) (hs : S ⊆ W)
    (hside : 1/2 ≤ (links g).side μ S) :
    let w := (links g).side μ S - 1/2
    μ.expect (pay links laws a.hx S) ≤
      beta*0.115*((1/2+w+0.006)*Charges.A w + Charges.m₁ w) := by
  let k := links g
  let D := g.val ∩ cutEdges S
  let F := active links S \ D
  let w := k.side μ S - 1/2
  have hd : Disjoint (interface P S) g.val := by
    refine disjoint_left.mpr fun e he hg => ?_
    exact (mem_sdiff.mp (s.active_subset a (hl (mem_inter.mpr ⟨hg,interface_subset _ _ he⟩)))).2 he
  have hup : W ⊆ k.U ∪ k.V := by
    rcases hw with rfl | rfl
    · exact k.left.inside.trans subset_union_left
    · exact k.right.inside.trans subset_union_right
  have hor : S ⊆ k.U ∨ S ⊆ k.V := by
    rcases hw with rfl | rfl
    · exact .inl (hs.trans k.left.inside)
    · exact .inr (hs.trans k.right.inside)
  have ha := k.heavy_bound k (laws g) a.hx (union_subset_union k.left.inside k.right.inside)
    hor s.small.mass hside s.split.split (hp.trans hup) (node_bounds a.hx a.h₁ s.split.node).2
      (s.split.mass a.hx a.h₁) hd
  have hm : μ.expect (fun T => if Odd (T ∩ cutEdges S).card then
        k.cleanChance (laws g) a.hx T else 0) ≤ 0.115 * Charges.A w := by
    refine le_trans (avg_mono μ ?_) ha
    intro T _
    split
    · exact (k.cleanChance_bounds (laws g) a.hx T).2
    · exact le_rfl
  have hn : 0 ≤ 0.115 * Charges.A w :=
    le_trans (sum_nonneg fun T _ => mul_nonneg (μ.prob_nonneg _)
      (ite_nonneg (k.cleanChance_bounds (laws g) a.hx T).1 le_rfl)) hm
  have h₁ : (∑ e ∈ D,x e) ≤ 1/2+w+0.006 := by
    unfold D w k
    linarith only [((links g).side_mass μ a.hx S).2]
  have h₂ : (∑ e ∈ F,x e) ≤ Charges.m₁ w := by
    rw [show F = active links S \ D from rfl,sum_sdiff_eq_sub hl]
    unfold Charges.m₁ w k
    linarith only [((links g).side_mass μ a.hx S).1,s.mass a]
  have hh : μ.expect (pay links laws a.hx S) ≤
      μ.expect (charge links laws a.hx S D) + μ.expect (charge links laws a.hx S F) := by
    rw [← μ.expect_add]
    refine avg_mono μ fun T ht => ?_
    rw [pay,s.full_charge laws a.hx ht]
    have he : active links S = D ∪ F := (union_sdiff_of_subset hl).symm
    rw [he,charge,charge,charge,sum_union (show Disjoint D F from disjoint_sdiff_self_right)]
    split <;> simp
  rw [mean_bundle links laws a.hx g inter_subset_left] at hh
  have hβ : 0 ≤ beta*0.115 := mul_nonneg beta_pos.le (by norm_num)
  have h₃ := mul_le_mul_of_nonneg_left hm (mul_nonneg beta_pos.le
    (show 0 ≤ ∑ e ∈ D, x e from sum_nonneg fun _ _ => a.hx.1 _))
  have h₄ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ beta_pos.le) hn
  refine hh.trans ((add_le_add (h₃.trans h₄)
    ((exceptional_mean links laws a.hx S F).trans (mul_le_mul_of_nonneg_left h₂ hβ))).trans_eq ?_)
  change _ = beta*0.115*((1/2+w+0.006)*Charges.A w + Charges.m₁ w)
  ring

private theorem big_peak (s : Terminal d r links S P) (t : Terminal d r links U P)
    (a : Actual d links) (laws : ∀ j, BoundaryLaw μ (links j).data)
    {g : ↥B.family} (hp : P ⊆ W) (hw : W = (links g).A ∨ W = (links g).B)
    (hl : g.val ∩ cutEdges S ⊆ active links S) (hl' : g.val ∩ cutEdges U ⊆ active links U)
    (hne : ¬ S ∪ U ⊆ W) (hside : 1/2 ≤ (links g).side μ S)
    (hadd : (links g).side μ S + (links g).side μ U = 1) :
    ∃ w, Charges.TerminalCases w ∧
      μ.expect (fun T => max (pay links laws a.hx S T) (pay links laws a.hx U T)) ≤
        beta*0.115*w := by
  have hs : S ⊆ W := by
    by_contra hn
    linarith only [bad_cut (μ := μ) s a hp hw hl hn,hside]
  have ht : ¬ U ⊆ W := fun h => hne (union_subset hs h)
  have hb := bad_cut (μ := μ) t a hp hw hl' ht
  let w := (links g).side μ S - 1/2
  refine ⟨(1/2+w+0.006)*Charges.A w + Charges.m₁ w + 0.63*1.00175 + 0.003 + 0.00025,
    .inr (.inr (.inl ⟨w,sub_nonneg.mpr hside,?_,?_,le_rfl⟩)),?_⟩
  · unfold w
    linarith only [((links g).side_range μ a.hx S).2]
  · unfold w
    linarith only [hb,hadd]
  · have ht' := mul_le_mul_of_nonneg_left (t.mass a)
      (show 0 ≤ beta*0.115 from mul_nonneg beta_pos.le (by norm_num))
    have h := exposed_side s a laws hp hw hl hs hside
    refine (max_pay links laws a.hx S U).trans ?_
    unfold w
    dsimp only at h
    linarith only [ht',h,t.mean a laws]

theorem exceptional_peak (s : Terminal d r links S P) (t : Terminal d r links U P)
    (a : Actual d links) (h : P ∩ U = P \ S) (l : PeakLayout links P S U)
    (laws : ∀ j, BoundaryLaw μ (links j).data) (g : ↥B.family) (hg : g ∈ l.sep)
    (hne : ¬(S ∪ U = (links g).A ∨ S ∪ U = (links g).B)) :
    ∃ w, Charges.TerminalCases w ∧
      μ.expect (fun T => max (pay links laws a.hx S T) (pay links laws a.hx U T)) ≤
        beta*0.115*w := by
  obtain ⟨W,hp,hw,hh⟩ : ∃ W, P ⊆ W ∧ (W = (links g).A ∨ W = (links g).B) ∧ W ⊆ S ∪ U := by
    rcases l.touch g hg with h | h
    · exact ⟨_,h.1,.inl rfl,h.2⟩
    · exact ⟨_,h.1,.inr rfl,h.2⟩
  have hn : ¬ S ∪ U ⊆ W := fun h => hne (hw.imp (fun e => (Subset.antisymm h hh).trans e)
    (fun e => (Subset.antisymm h hh).trans e))
  have hb := (links g).side_add μ a.hx (opposite_disjoint s t a h).symm (l.cross g hg)
  obtain ⟨hl,hr⟩ := l.live g hg
  rcases le_total (1/2) ((links g).side μ S) with hs | hs
  · exact big_peak s t a laws hp hw hl hr hn hs hb
  have hh := big_peak t s a laws hp hw hr hl (by rw [union_comm]; exact hn)
    (by linarith only [hs,hb] : 1/2 ≤ (links g).side μ U) (by linarith only [hb])
  simpa only [max_comm (pay links laws a.hx U _)] using hh

end RecursiveTSP.Classification
