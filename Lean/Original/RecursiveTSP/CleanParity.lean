import RecursiveTSP.CleanTail

/-!
# The two clean tests at the separating bundle

If the two shores exhaust the extremal shore, its two tree labels force
matching parities. For strict inclusion the exterior exclusions allow
the stronger internal test on both the heavy side and the union.
-/
noncomputable section
namespace RecursiveTSP.Link
open TSPGap Finset Retention Exterior Classical

variable {n : ℕ} {x : Sym2 (Fin n) → ℝ} {r : RootEdge n} {G : Labels n}
  {μ : TreeDist n (r.restrict x)} (g : Link x r G) (K : BoundaryLaw μ g.data)
  (hx : x ∈ subtourLP n) {S S' U : Shore n}

private theorem strict_odd (hu : g.Oriented (S ∪ S') U) (hd : Disjoint S S')
    (hn : S.Nonempty) (hw : S ∪ S' ≠ U) :
    μ.expect (fun T => if Odd (T ∩ cutEdges S').card ∧ ¬Odd (T ∩ cutEdges S).card then
      g.cleanChance K hx T else 0) ≤ 0.115 * 0.011625 := by
  have hs := Finset.ssubset_iff_subset_ne.mpr ⟨hu.sub,hw⟩
  have ht := g.even_tail K hx hu Subset.rfl hs (hn.mono subset_union_left)
  rw [ite_eq_right hw] at ht
  have hm := g.split_budget hx hu.side hu.sub
  rw [inter_eq_left.mpr hu.crosses] at hm
  have hext : 0 ≤ ∑ e ∈ betweenEdges (S ∪ S') (g.U ∪ g.V)ᶜ, x e :=
    sum_nonneg fun _ _ => hx.1 _
  have hg : 0.9915 ≤ ∑ e ∈ G, x e := by
    rw [g.label,sum_betweenEdges x g.marked.sep]
    exact g.marked.mass hx
  refine le_trans ?_ (ht.trans (by linarith only [hu.cut,hu.small hw,hm,hext,hg]))
  refine avg_mono μ fun T hT => ?_
  have hn := (g.cleanChance_bounds K hx T).1
  split
  · rename_i ho
    by_cases hc : g.cleanChance K hx T = 0
    · simp only [hc,ite_self,le_refl]
    have hc' := g.success_one (g.clean_success K hx hT hc)
    have heq : (T ∩ cutEdges (S ∪ S')).card =
        (T ∩ (cutEdges (S ∪ S') \ G)).card + (G ∩ T).card := by
      rw [inter_comm G T,← card_union_of_disjoint
        (disjoint_left.mpr (fun _ ha hb =>
          (mem_sdiff.mp (mem_inter.mp ha).2).2 (mem_inter.mp hb).2)),
        ← inter_union_distrib_left,sdiff_union_of_subset hu.crosses]
    have ho' := odd_joined hd ho.1 ho.2
    rw [heq,hc',Nat.odd_add_one,Nat.not_odd_iff_even] at ho'
    rw [ite_eq_left ho']
  · exact ite_nonneg hn le_rfl

theorem clean_tests (hd : Disjoint S S') (he : S ∪ S' = g.A ∨ S ∪ S' = g.B)
    (hn : S.Nonempty) (hn' : S'.Nonempty) (hc : cutSum x S ≤ 2.00025)
    (hc' : cutSum x S' ≤ 2.00025) :
    let m := 1.00175 - 0.9885 * g.side μ S
    let y := μ.expect (fun T => if Even (T ∩ (cutEdges S \ G)).card then
      g.cleanChance K hx T else 0)
    let o := μ.expect (fun T => if Odd (T ∩ cutEdges S').card ∧ ¬Odd (T ∩ cutEdges S).card then
      g.cleanChance K hx T else 0)
    (y ≤ 0.115 * (1.23*m + 0.00025) ∧ o ≤ 0) ∨
      (y ≤ 0.115*m ∧ o ≤ 0.115*0.011625) := by
  obtain ⟨U,hu⟩ := g.oriented he
  have hs : S ⊂ U := by
    refine ⟨subset_union_left.trans hu.sub,?_⟩
    obtain ⟨a,ha⟩ := hn'
    exact fun h => disjoint_left.mp hd (h (hu.sub (mem_union.mpr (.inr ha)))) ha
  have h1 := g.even_tail K hx hu subset_union_left hs hn
  have h2 := g.split_budget hx hu.side hs.1
  have h3 := (g.side_mass μ hx S).1
  dsimp only
  by_cases hw : S ∪ S' = U
  · left
    constructor
    · rw [ite_eq_left hw,← hw] at h1
      have hdif : (S ∪ S') \ S = S' := by
        ext a
        rw [mem_sdiff,mem_union]
        exact ⟨fun h => h.1.resolve_left h.2,fun h =>
          ⟨.inr h,disjoint_left.mp hd.symm h⟩⟩
      rw [hdif,sum_betweenEdges x hd] at h1
      rw [← hw,hdif,sum_betweenEdges x hd] at h2
      have hl := hx.2.2 S hn (fun eq =>
        g.data.root (g.side_subset hu.side (hs.1 (eq.symm ▸ mem_univ _))))
      have hl' := hx.2.2 S' hn' (fun eq => g.data.root
        (g.side_subset hu.side (hu.sub (mem_union.mpr (.inr (eq.symm ▸ mem_univ _))))))
      have hb := hu.cut
      linarith only [h1,h2,h3,hl,hl',hc,hc',hb,cutSum_add_cutSum_of_disjoint x hd]
    · conv_rhs => rw [← μ.expect_const 0]
      refine avg_mono μ fun T hT => ?_
      split
      · rename_i ho
        by_cases hc : g.cleanChance K hx T = 0
        · exact hc.le
        obtain ⟨ht,ha⟩ := g.cleanChance_ne K hx hc
        have h := (K.plan hx).clean_even hx hT ha g.sep rfl sdiff_subset sdiff_subset ht
        have hh : (cutEdges U ∩ T).card = 2 := hu.side.elim
          (fun e => e.symm ▸ h.1) (fun e => e.symm ▸ h.2)
        have ho' := odd_joined hd ho.1 ho.2
        rw [hw,inter_comm,hh,Nat.odd_iff] at ho'
        omega
      exact le_rfl
  · right
    rw [ite_eq_right hw] at h1
    have h4 : 0 ≤ ∑ e ∈ betweenEdges S (g.U ∪ g.V)ᶜ, x e :=
      sum_nonneg fun _ _ => hx.1 _
    exact ⟨by linarith only [h1,h2,h3,h4,hc,hu.small hw],g.strict_odd K hx hu hd hn hw⟩

end RecursiveTSP.Link
