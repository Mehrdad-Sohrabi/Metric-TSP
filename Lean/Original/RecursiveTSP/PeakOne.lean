import RecursiveTSP.PeakRemain

/-! The unique separating bundle case of the terminal inequality.
The small common part of the two cuts is paid only once. All other
contributions use the conditional heavy or light side estimate. -/

noncomputable section
namespace RecursiveTSP.Classification.PeakLayout
open TSPGap Finset Price Retention Geometry Exterior TerminalReference CleanLabels Classical

variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ} {r : RootEdge n}
  {B : Bundles c x} {d : Grid c x} {μ : TreeDist n (r.restrict x)}
  {links : ∀ h : ↥B.family, Link x r h.val}
  {S U V P : Shore n} {g k : ↥B.family} {D E T : Labels n}
  (laws : ∀ h, BoundaryLaw μ (links h).data)
  (hx : x ∈ subtourLP n)

private theorem edge_charge (e : Sym2 (Fin n)) (k : ↥B.family) (he : e ∈ k.val)
    (S : Shore n) {z : ℝ} (h : μ.expect (fun T => if Odd (T ∩ cutEdges S).card then
      ((laws k).plan hx).chance hx T else 0) ≤ 0.115 * z) :
    μ.expect (fun T => if Odd (T ∩ cutEdges S).card then cleanDiscount links laws hx T e else 0)
      ≤ beta * 0.115 * (x e * z) := by
  have hn := mul_nonneg beta_pos.le (hx.1 e)
  refine le_trans (b := μ.expect (fun T => beta * x e * (if Odd (T ∩ cutEdges S).card then
    ((laws k).plan hx).chance hx T else 0))) ?_ ?_
  · apply avg_mono
    intro T _
    split
    · apply le_trans (sub_le_self _ (nonnegative links laws hx T e).1)
      have hm : e ∈ B.marked := mem_biUnion.mpr ⟨_,k.property,he⟩
      rw [Acceptance.discount,ite_eq_left hm,acceptance,Acceptance.ofPlans_on_bundle hx _ k e he]
      exact le_rfl
    rw [mul_zero]
  rw [μ.expect_mul_left]
  exact (mul_le_mul_of_nonneg_left h hn).trans_eq (by ring)

private theorem ancestors (V : Shore n) (D : Labels n)
    {z : ℝ} (h : ∀ e ∈ D, ∃ k : ↥B.family, e ∈ k.val ∧
      μ.expect (fun T => if Odd (T ∩ cutEdges V).card then ((laws k).plan hx).chance hx T else 0)
        ≤ 0.115 * z) :
    μ.expect (charge links laws hx V D) ≤ beta * 0.115 * ((∑ e ∈ D, x e)*z) := by
  have hh : charge links laws hx V D = fun T =>
      ∑ e ∈ D, if Odd (T ∩ cutEdges V).card then cleanDiscount links laws hx T e else 0 := by
    funext T
    by_cases hv : Odd (T ∩ cutEdges V).card <;> simp [charge,hv]
  rw [hh,avg_sum μ D (fun e T => if Odd (T ∩ cutEdges V).card then cleanDiscount links laws hx T e else 0),
    sum_mul,mul_sum]
  refine sum_le_sum fun e he => ?_
  obtain ⟨k,hk,hb⟩ := h e he
  exact edge_charge laws hx e k hk V hb

private theorem common_mean (E : Labels n) :
    μ.expect (fun T => ∑ e ∈ E, cleanDiscount links laws hx T e) ≤
      beta * 0.115 * ∑ e ∈ E, x e := by
  rw [avg_sum μ E (fun e T => cleanDiscount links laws hx T e),mul_sum]
  refine sum_le_sum fun e he => ?_
  refine le_trans (b := μ.expect (fun T => (acceptance links laws hx).discount T e)) ?_ ?_
  · exact avg_mono μ fun T _ => sub_le_self _ (nonnegative links laws hx T e).1
  by_cases hm : e ∈ B.marked
  · simp only [Acceptance.discount,ite_eq_left hm]
    rw [μ.expect_mul_left,(acceptance links laws hx).mean e hm,mul_right_comm]
  simp only [Acceptance.discount,ite_eq_right hm,μ.expect_const]
  exact mul_nonneg (mul_nonneg beta_pos.le (by norm_num)) (hx.1 e)

private theorem rem_mass (s : Terminal d r links S P) (a : Actual d links)
    (hg : g.val ∩ cutEdges S ⊆ active links S) (E : Labels n) :
    (∑ e ∈ rem links g E S, x e) + (∑ e ∈ g.val ∩ cutEdges S, x e) ≤ 1.00175 := by
  refine le_trans (add_le_add (sum_lower a.hx (show rem links g E S ⊆
    active links S \ (g.val ∩ cutEdges S) from sdiff_subset)) le_rfl) ?_
  rw [sum_sdiff hg]
  exact s.mass a

private theorem rem_pay (s : Terminal d r links S P) (a : Actual d links)
    (hT : μ.prob T ≠ 0) (hg : g.val ∩ cutEdges S ⊆ active links S) (E : Labels n) :
    pay links laws a.hx S T ≤ charge links laws a.hx S (g.val ∩ cutEdges S) T +
      charge links laws a.hx S (rem links g E S) T + ∑ e ∈ E, cleanDiscount links laws a.hx T e := by
  have hh : active links S \ (g.val ∩ cutEdges S) ⊆ rem links g E S ∪ E := by
    intro e he
    by_cases he' : e ∈ E
    · exact mem_union_right _ he'
    exact mem_union_left _ (mem_sdiff.mpr ⟨he,he'⟩)
  rw [pay,s.full_charge laws a.hx hT,add_assoc]
  have he : charge links laws a.hx S E T ≤ ∑ e ∈ E, cleanDiscount links laws a.hx T e := by
    unfold charge
    split
    · exact le_rfl
    exact sum_nonneg fun e _ => (nonnegative links laws a.hx T e).2
  have hs := (charge_le_of_cover laws a.hx S _ hh T).trans (add_le_add le_rfl he)
  refine le_trans ?_ (add_le_add le_rfl hs)
  rw [← add_charge laws a.hx S disjoint_sdiff_self_right,union_sdiff_of_subset hg]

theorem one (s : Terminal d r links S P) (t : Terminal d r links U P)
    (a : Actual d links) (h : P ∩ U = P \ S) (l : PeakLayout links P S U)
    (hg : l.sep = {g}) (he : S ∪ U = (links g).A ∨ S ∪ U = (links g).B)
    (hs : 1/2 ≤ (links g).side μ S) :
    Goal laws a.hx S U := by
  let E := betweenEdges U S \ interface P S
  let w := (links g).side μ S - 1/2
  let D := rem links g E
  have hw : 0 ≤ w := sub_nonneg.mpr hs
  have hw' : w ≤ 1/2 := by unfold w; linarith only [((links g).side_range μ a.hx S).2]
  have hg' : g ∈ l.sep := hg.symm ▸ mem_singleton_self g
  have hd := opposite_disjoint s t a h
  have hadd := (links g).side_add μ a.hx hd.symm (l.cross g hg')
  have hsize : (∑ e ∈ E, x e) ≤ 0.00175 := by
    unfold E
    rw [sum_sdiff_eq_sub (part_between h),sum_betweenEdges x hd]
    linarith only [small_pair_mass t.small s.small a.hx hd,s.split.mass a.hx a.h₁]
  have hj : Disjoint (interface P S) g.val :=
    disjoint_left.mpr fun e he he' => (mem_sdiff.mp (s.active_subset a
      ((l.live g hg').1 (mem_inter.mpr ⟨he',interface_subset P S he⟩)))).2 he
  have hP : P ⊆ (links g).A ∪ (links g).B := (l.touch g hg').elim
    (fun h => h.1.trans subset_union_left) (fun h => h.1.trans subset_union_right)
  have hh : μ.expect (charge links laws a.hx S (D S)) ≤
      beta * 0.115 * ((∑ e ∈ D S, x e)*Charges.A w) := by
    apply ancestors
    intro e hi
    obtain ⟨k,hk,hc,hk'⟩ := l.rem_ancestor hg he (.inl rfl) hi
    exact ⟨k,hk,(links g).heavy_bound (links k) (laws k) a.hx hc hk' s.small.mass hs
      s.split.split (hP.trans hc) (node_bounds a.hx a.h₁ s.split.node).2 (s.split.mass a.hx a.h₁) hj⟩
  have hl : μ.expect (charge links laws a.hx U (D U)) ≤
      beta * 0.115 * ((∑ e ∈ D U, x e)*Charges.B w) := by
    apply ancestors
    intro e hi
    obtain ⟨k,hk,hc,hk'⟩ := l.rem_ancestor hg he (.inr rfl) hi
    rw [show w = 1/2 - (links g).side μ U by unfold w; linarith only [hadd]]
    exact ⟨k,hk,(links g).light_bound (links k) (laws k) a.hx hc hk' t.small.mass
      (by linarith only [hadd,hs]) t.small.nonempty⟩
  have hp : μ.expect (fun T => max (pay links laws a.hx S T) (pay links laws a.hx U T)) ≤
      μ.expect (fun T => joint laws a.hx S U g T + charge links laws a.hx S (D S) T +
        charge links laws a.hx U (D U) T + ∑ e ∈ E, cleanDiscount links laws a.hx T e) := by
    apply avg_mono
    intro T hT
    apply max_le
    · refine (rem_pay laws s a hT (l.live g hg').1 E).trans ?_
      have h₁ : charge links laws a.hx S (g.val ∩ cutEdges S) T ≤ joint laws a.hx S U g T :=
        le_max_left _ _
      exact add_le_add ((add_le_add h₁ le_rfl).trans
        (le_add_of_nonneg_right (charge_nonneg links laws a.hx U (D U) T))) le_rfl
    refine (rem_pay laws t a hT (l.live g hg').2 E).trans ?_
    have h₂ : charge links laws a.hx U (g.val ∩ cutEdges U) T ≤ joint laws a.hx S U g T :=
      le_max_right _ _
    exact add_le_add (add_le_add (h₂.trans
      (le_add_of_nonneg_right (charge_nonneg links laws a.hx S (D S) T))) le_rfl) le_rfl
  rw [μ.expect_add,μ.expect_add,μ.expect_add] at hp
  have hl' : (∑ e ∈ D U, x e) ≤ Charges.m₂ w := by
    unfold D Charges.m₂ w
    linarith only [rem_mass t a (l.live g hg').2 E,hadd,((links g).side_mass μ a.hx U).1]
  refine ⟨_,.inr (.inr (.inr (.inr ⟨w,hw,hw',le_rfl⟩))),hp.trans ?_⟩
  refine le_trans (add_le_add (add_le_add (add_le_add
    (joint_bound laws s t a h he hs) hh) hl) (common_mean laws a.hx E)) ?_
  rw [← mul_add,← mul_add,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg beta_pos.le (by norm_num))
  have ha := mul_le_mul_of_nonneg_right (rem_mass s a (l.live g hg').1 E) (A_nonneg hw hw')
  have hb := mul_le_mul_of_nonneg_right hl' (B_nonneg hw)
  linarith only [ha,hb,hsize]

end RecursiveTSP.Classification.PeakLayout
