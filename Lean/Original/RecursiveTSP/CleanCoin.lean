import RecursiveTSP.SideBounds
import RecursiveTSP.CleanChance

/-! A clean discount on the separating bundle has no side-coin error.
Both orientations are charged only once. -/

noncomputable section
namespace RecursiveTSP.Link
open TSPGap Finset Exterior Retention
open scoped Classical

variable {n : ℕ} {x : Sym2 (Fin n) → ℝ} {r : RootEdge n} {G : Labels n}
  {μ : TreeDist n (r.restrict x)} (g : Link x r G) (K : BoundaryLaw μ g.data)
  (hx : x ∈ subtourLP n) {S S' : Shore n}

theorem clean_coin (hs : 1/2 ≤ g.side μ S) :
    μ.expect (fun T => if Odd (T ∩ cutEdges S).card then g.cleanChance K hx T else 0) ≤
      (1 - g.side μ S)*0.115 + (2*g.side μ S-1)*
        μ.expect (fun T => if Even (T ∩ (cutEdges S \ G)).card then g.cleanChance K hx T else 0) := by
  have hU : Disjoint (internalEdges g.U) G := by
    refine disjoint_left.mpr fun e he hg => ?_
    rw [g.label] at hg
    obtain ⟨_,a,_,b,hb,rfl⟩ := mem_filter.mp hg
    exact disjoint_left.mp g.left.outside (mem_internalEdges_pair.mp he).2.2 hb
  have hV : Disjoint (internalEdges g.V) G := by
    refine disjoint_left.mpr fun e he hg => ?_
    rw [g.label] at hg
    obtain ⟨_,a,ha,b,_,rfl⟩ := mem_filter.mp hg
    exact disjoint_left.mp g.right.outside (mem_internalEdges_pair.mp he).2.1 ha
  have he : ∀ T R, g.success T → g.success R → T \ G = R \ G →
      g.cleanChance K hx T = g.cleanChance K hx R := by
    intro T R ht hr h
    have hu : full g.U T ↔ full g.U R := by
      rw [full,full,inter_comm _ T,inter_comm _ R,same_outside h hU]
    have hv : full g.V T ↔ full g.V R := by
      rw [full,full,inter_comm _ T,inter_comm _ R,same_outside h hV]
    have hp := g.chance_eq g K hx (union_subset_union g.left.inside g.right.inside) ht hr h
    simp only [cleanChance,PairPlan.dirty,PairPlan.Clean,hu,hv,ht.2.2.2,hr.2.2.2,hp]
  have hmiss : μ.expect (g.missed (g.cleanChance K hx)) = 0 := by
    apply sum_eq_zero
    intro T _
    by_cases hz : μ.prob T = 0
    · simp [hz]
    by_cases hc : g.cleanChance K hx T = 0
    · simp [missed,hc]
    rw [missed,ite_eq_left (g.clean_success K hx hz hc),mul_zero]
  have hu : μ.expect (g.cleanChance K hx) ≤ 0.115 :=
    (avg_mono μ fun T _ => (g.cleanChance_bounds K hx T).2).trans_eq ((K.plan hx).chance_mean hx)
  have ht := g.coin_bound hx K.entropy S _ (fun T => (g.cleanChance_bounds K hx T).1)
    he le_rfl (by linarith only [hs])
  rw [hmiss,mul_zero,add_zero] at ht
  exact ht.trans (add_le_add (mul_le_mul_of_nonneg_left hu
    (sub_nonneg.mpr (g.side_range μ hx S).2)) le_rfl)

private theorem saves {w X H Y O : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1/2)
    (hx : 0.9885*(1/2+w) ≤ X)
    (hh : H ≤ (1-(1/2+w))*0.115 + (2*(1/2+w)-1)*Y)
    (hy : (Y ≤ 0.115*(1.23*Charges.m₁ w + 0.00025) ∧ O ≤ 0) ∨
      (Y ≤ 0.115*Charges.m₁ w ∧ O ≤ 0.115*0.011625)) :
    X*H + max (0.01175-1.9885*w) 0 * 0.115 + (0.506-w)*O ≤
      0.115 * (X * Charges.A w + Charges.E w) := by
  have hn : 0 ≤ X := by linarith
  have hs := mul_le_mul_of_nonneg_right hx
    (show 0 ≤ 0.0115*(1/2+w) + 2*w*(0.023/2 - 0.00025) by linarith)
  have hcorr := Charges.correction_le hw hw'
  have hm : 0 ≤ Charges.m₁ w := by unfold Charges.m₁; linarith
  have hc : X*H ≤ X*((1-(1/2+w))*0.115 + (2*(1/2+w)-1)*Y) :=
    mul_le_mul_of_nonneg_left hh hn
  unfold Charges.A Charges.E
  rcases hy with ⟨hy,ho⟩ | ⟨hy,ho⟩
  · have hu := mul_le_mul_of_nonneg_left hy (mul_nonneg hn (show 0 ≤ 2*w by linarith))
    linarith only [hc,hu,hs,hcorr,le_max_right
      (0.011625*(0.506-w)-2*w*0.23*0.9885*(0.5+w)*Charges.m₁ w) (0:ℝ),
      mul_le_mul_of_nonneg_left ho (by linarith : 0 ≤ 0.506-w)]
  have hu := mul_le_mul_of_nonneg_left hy (mul_nonneg hn (show 0 ≤ 2*w by linarith))
  have hv := mul_le_mul_of_nonneg_right hx (show 0 ≤ 2*w*0.23*Charges.m₁ w by positivity)
  linarith only [hc,hu,hs,hcorr,hv,le_max_left
    (0.011625*(0.506-w)-2*w*0.23*0.9885*(0.5+w)*Charges.m₁ w) (0:ℝ),
    mul_nonneg hw hn,mul_le_mul_of_nonneg_left ho (by linarith : 0 ≤ 0.506-w)]

private theorem pay_once {X Z w : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1/2)
    (hx' : 0.9885 * (1/2+w) ≤ X) (hz : Z ≤ 0.506-w) (S S' : Shore n) :
    μ.expect (fun T => max
      (if Odd (T ∩ cutEdges S).card then beta * X * g.cleanChance K hx T else 0)
      (if Odd (T ∩ cutEdges S').card then beta * Z * g.cleanChance K hx T else 0)) ≤
    beta * (X * μ.expect (fun T => if Odd (T ∩ cutEdges S).card then g.cleanChance K hx T else 0) +
      max (0.01175-1.9885*w) 0 * 0.115 + (0.506-w) *
        μ.expect (fun T => if Odd (T ∩ cutEdges S').card ∧ ¬ Odd (T ∩ cutEdges S).card
          then g.cleanChance K hx T else 0)) := by
  let tau := max (0.01175-1.9885*w) 0
  have ht : 0 ≤ tau := le_max_right _ _
  have hl : Z ≤ X + tau := by
    have : 0.01175 - 1.9885*w ≤ tau := le_max_left _ _
    linarith
  have hX : 0 ≤ X := by linarith
  refine le_trans (b := μ.expect (fun T => beta * (X *
      (if Odd (T ∩ cutEdges S).card then g.cleanChance K hx T else 0) +
      tau * (K.plan hx).chance hx T + (0.506-w) *
        (if Odd (T ∩ cutEdges S').card ∧ ¬ Odd (T ∩ cutEdges S).card
          then g.cleanChance K hx T else 0)))) ?_ ?_
  · apply avg_mono
    intro T _
    obtain ⟨hn,hp⟩ := g.cleanChance_bounds K hx T
    have h₁ := mul_le_mul_of_nonneg_left hp ht
    have h₂ := mul_le_mul_of_nonneg_right hl hn
    have h₃ := mul_le_mul_of_nonneg_right hz hn
    have h₄ := mul_nonneg ht hn
    have h₅ := mul_nonneg hX hn
    have h₆ := mul_nonneg (show 0 ≤ 0.506-w by linarith) hn
    have hm := beta_pos.le
    simp only [mul_assoc]
    by_cases h : Odd (T ∩ cutEdges S).card <;> by_cases h' : Odd (T ∩ cutEdges S').card <;>
      simp only [h,h',not_true_eq_false,not_false_eq_true,and_true,and_false,ite_true,ite_false,
        mul_zero,zero_add,add_zero] <;> apply max_le <;>
      first | exact mul_le_mul_of_nonneg_left (by linarith only [h₁,h₂,h₃,h₄,h₅,h₆]) hm
            | exact mul_nonneg hm (by linarith only [h₁,h₂,h₃,h₄,h₅,h₆])
  rw [μ.expect_mul_left,μ.expect_add,μ.expect_add,μ.expect_mul_left,μ.expect_mul_left,
    μ.expect_mul_left,(K.plan hx).chance_mean hx]

theorem clean_side_of_tests (hd : Disjoint S S')
    (he : S ∪ S' = g.A ∨ S ∪ S' = g.B) (hs : 1/2 ≤ g.side μ S)
    (h : let m := 1.00175 - 0.9885 * g.side μ S
         let y := μ.expect (fun T => if Even (T ∩ (cutEdges S \ G)).card then g.cleanChance K hx T else 0)
         let o := μ.expect (fun T => if Odd (T ∩ cutEdges S').card ∧ ¬Odd (T ∩ cutEdges S).card
            then g.cleanChance K hx T else 0)
         (y ≤ 0.115 * (1.23*m + 0.00025) ∧ o ≤ 0) ∨ (y ≤ 0.115*m ∧ o ≤ 0.115*0.011625)) :
    let w := g.side μ S - 1/2
    μ.expect (fun T => max
      (if Odd (T ∩ cutEdges S).card then beta * (∑ e ∈ G ∩ cutEdges S, x e) *
        g.cleanChance K hx T else 0)
      (if Odd (T ∩ cutEdges S').card then beta * (∑ e ∈ G ∩ cutEdges S', x e) *
        g.cleanChance K hx T else 0)) ≤
    beta * 0.115 * ((∑ e ∈ G ∩ cutEdges S, x e) * Charges.A w + Charges.E w) := by
  have hg : G ⊆ cutEdges (S ∪ S') := by
    intro e h
    rw [g.label] at h
    obtain ⟨_,a,ha,b,hb,rfl⟩ := mem_filter.mp h
    rcases he with he|he
    · rw [he]
      exact mem_cutEdges_pair.mpr (.inl ⟨ha,disjoint_left.mp g.marked.sep.symm hb⟩)
    rw [he]
    exact mem_cutEdges_pair.mpr (.inr ⟨hb,disjoint_left.mp g.marked.sep ha⟩)
  let w := g.side μ S - 1/2
  have hw : 0 ≤ w := sub_nonneg.mpr hs
  have hw' : w ≤ 1/2 := by unfold w; linarith only [(g.side_range μ hx S).2]
  have hw₁ : 1/2+w = g.side μ S := by unfold w; ring
  have hx' := (g.side_mass μ hx S).1
  rw [← hw₁] at hx'
  have hz : (∑ e ∈ G ∩ cutEdges S', x e) ≤ 0.506-w := by
    linarith only [g.side_add μ hx hd hg,hw₁,(g.side_mass μ hx S').2]
  apply le_trans (g.pay_once K hx hw hw' hx' hz S S')
  rw [mul_assoc beta]
  apply mul_le_mul_of_nonneg_left _ beta_pos.le
  refine saves (Y := μ.expect (fun T => if Even (T ∩ (cutEdges S \ G)).card then g.cleanChance K hx T else 0)) hw hw' hx' ?_ ?_
  · rw [hw₁]
    exact g.clean_coin K hx hs
  simp only [Charges.m₁,hw₁]
  exact h

end RecursiveTSP.Link
