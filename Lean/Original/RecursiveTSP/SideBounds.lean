import RecursiveTSP.SideCoin
import RecursiveTSP.ReferenceTree

/-! The two conditional parity estimates for a bundle and its ancestors. -/

noncomputable section
namespace RecursiveTSP.Link
open TSPGap Finset Exterior Retention

variable {n : ℕ} {x : Sym2 (Fin n) → ℝ} {r : RootEdge n}
  {G H : Labels n} (g : Link x r G) {μ : TreeDist n (r.restrict x)}
  (k : Link x r H) (K : BoundaryLaw μ k.data) (hx : x ∈ subtourLP n)
  {S P : Shore n}

private theorem split_mean (F D : Labels n) :
    K.hitMean hx F = K.hitMean hx (F \ D) + K.hitMean hx (F ∩ D) := by
  have he : (fun T => ((T ∩ F).card : ℝ) * (K.plan hx).chance hx T) =
      (fun T => ((T ∩ (F \ D)).card : ℝ) * (K.plan hx).chance hx T +
        ((T ∩ (F ∩ D)).card : ℝ) * (K.plan hx).chance hx T) := by
    funext T
    rw [← add_mul,← Nat.cast_add,← card_union_of_disjoint (disjoint_left.mpr
      fun e he he' => (mem_sdiff.mp (mem_inter.mp he).2).2 (mem_inter.mp (mem_inter.mp he').2).2),
      ← inter_union_distrib_left,sdiff_union_inter]
  rw [BoundaryLaw.hitMean,BoundaryLaw.hitMean,BoundaryLaw.hitMean,he,μ.expect_add,add_div]

private theorem hit_inside (A : Labels n) (ha : A ⊆ internalEdges (k.U ∪ k.V)) :
    K.hitMean hx A ≤ (∑ e ∈ A, x e) + 0.01 := by
  let W := k.U ∪ k.V
  let F := internalEdges W
  let p := K.plan hx
  have ht : K.hitMean hx F = (W.card : ℝ)-1 := by
    have he : μ.expect (fun T => ((T ∩ F).card : ℝ) * p.chance hx T) =
        μ.expect (fun T => ((W.card : ℝ)-1) * p.chance hx T) := by
      refine sum_congr rfl fun T _ => ?_
      by_cases hT : μ.prob T = 0
      · simp [hT]
      by_cases hz : p.chance hx T = 0
      · simp [hz]
      obtain ⟨i,j,hij⟩ := p.supported hx hz
      have htr := μ.support_spanningTree _ hT
      have h₁ := (inducesTreeOn_iff_card htr W).mp ⟨htr,hij.1⟩
      rw [inter_comm] at h₁
      have h₂ : ((T ∩ F).card : ℝ)+1 = (W.card : ℝ) := by exact_mod_cast h₁
      dsimp only
      rw [← h₂,add_sub_cancel_right]
    rw [BoundaryLaw.hitMean,he,μ.expect_mul_left,p.chance_mean]
    ring
  have hl := p.internal_count_lower hx K.entropy k.data.nonempty (show F \ A ⊆ F from sdiff_subset)
  rw [expCard_prob_eq_sum μ (sdiff_subset.trans (internalEdges_subset_edgeFinset W)),
    sum_congr rfl (fun e he => K.inside e (mem_sdiff.mp he).1),
    sum_sdiff_eq_sub ha,sum_internalEdges_eq hx] at hl
  have he := split_mean k K hx F A
  rw [inter_eq_right.mpr ha,ht] at he
  have hh : 0.115 * K.hitMean hx (F \ A) =
      μ.expect (fun T => ((T ∩ (F \ A)).card : ℝ) * p.chance hx T) :=
    mul_div_cancel₀ _ (by norm_num)
  linarith only [hh,hl,he,k.data.cut]

private theorem removed_mass (S : Shore n) :
    (∑ e ∈ cutEdges S \ G, x e) = cutSum x S - ∑ e ∈ G ∩ cutEdges S, x e := by
  have h := sum_sdiff (f := x) (show G ∩ cutEdges S ⊆ cutEdges S from inter_subset_right)
  have he : cutEdges S \ (G ∩ cutEdges S) = cutEdges S \ G := by
    ext; simp only [mem_sdiff,mem_inter]; tauto
  rw [he] at h
  exact eq_sub_iff_add_eq.mpr h

private theorem heavy_mean (hs : S ⊆ k.U ∨ S ⊆ k.V) (hS : cutSum x S ≤ 2.00025)
    (hP : P ⊆ k.U ∪ k.V) (hj : 0.9985 ≤ ∑ e ∈ interface P S, x e)
    (hd : Disjoint (interface P S) G) :
    K.hitMean hx (cutEdges S \ G) ≤
      1 - 0.003/2 + 1.23*Charges.m₁ (g.side μ S - 1/2) + 0.020/2 := by
  let D := cutEdges (k.U ∪ k.V)
  let F := cutEdges S \ G
  obtain ⟨h₁,h₂⟩ := k.separated hs
  have ht : F \ D ⊆ internalEdges (k.U ∪ k.V) :=
    (sdiff_subset_sdiff sdiff_subset Subset.rfl).trans h₁
  have ha := hit_inside k K hx _ ht
  have hb : K.hitMean hx (F ∩ D) ≤ 1.23 * (∑ e ∈ F ∩ D, x e) := by
    have hf : F ∩ D ⊆ cutEdges S ∩ D := inter_subset_inter sdiff_subset Subset.rfl
    exact h₂.elim (fun h => K.hit_bound hx (.inl rfl) (hf.trans h))
      (fun h => K.hit_bound hx (.inr rfl) (hf.trans h))
  have hi : interface P S ⊆ F \ D := by
    intro e he
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨interface_subset P S he,disjoint_left.mp hd he⟩,?_⟩
    have hh := internalEdges_mono hP (interface_internal P S he)
    intro hc
    obtain ⟨_,u,_,v,hv,rfl⟩ := mem_filter.mp hc
    exact mem_compl.mp hv ((mem_internalEdges.mp hh).2 v (by simp))
  have hmin := hj.trans (sum_le_sum_of_subset_of_nonneg hi fun e _ _ => hx.1 e)
  have hsum : (∑ e ∈ F \ D, x e) + (∑ e ∈ F ∩ D, x e) = ∑ e ∈ F, x e := by
    rw [← sum_union (disjoint_left.mpr (fun e he he' =>
      (mem_sdiff.mp he).2 (mem_inter.mp he').2)),sdiff_union_inter]
  rw [removed_mass] at hsum
  rw [split_mean k K hx F D,Charges.m₁]
  linarith only [ha,hb,hmin,hsum,hS,(g.side_mass μ hx S).1]

/-- The heavy-side bound A for any upstream acceptance test. -/
theorem heavy_bound (hc : g.A ∪ g.B ⊆ k.U ∪ k.V) (hs : S ⊆ k.U ∨ S ⊆ k.V)
    (hS : cutSum x S ≤ 2.00025) (hside : 1/2 ≤ g.side μ S)
    (hw : SplitWitness r S P) (hP : P ⊆ k.U ∪ k.V) (hp : cutSum x P ≤ 2.003)
    (hj : 0.9985 ≤ ∑ e ∈ interface P S, x e) (hd : Disjoint (interface P S) G) :
    μ.expect (fun T => if Odd (T ∩ cutEdges S).card then (K.plan hx).chance hx T else 0) ≤
      0.115 * Charges.A (g.side μ S - 1/2) := by
  let p := K.plan hx
  let F := cutEdges S \ G
  have ht := g.chance_coin_bound k K hx hc S le_rfl (by linarith only [hside])
  have hf := p.failed_le hx K.entropy K.inside hw.nonempty hP
  have hu : μ.expect (fun T => (if Even (T ∩ F).card then p.chance hx T else 0) +
      p.chance hx T) ≤ μ.expect (fun T => ((T ∩ F).card : ℝ) * p.chance hx T +
      2 * p.failed hx P T) := by
    apply avg_mono
    intro T hT
    have hn := (p.chance_bounds hx T).1
    have hn' := p.failed_nonneg hx P T
    by_cases hz : (T ∩ F).card = 0
    · have hnf : ¬ full P T := by
        intro hh
        have hi : interface P S ∩ T ⊆ T ∩ F :=
          fun e he => mem_inter.mpr ⟨(mem_inter.mp he).2,mem_sdiff.mpr
            ⟨interface_subset P S (mem_inter.mp he).1,disjoint_left.mp hd (mem_inter.mp he).1⟩⟩
        have hcross := (hw.cross (μ.support_spanningTree _ hT) hh).trans (card_le_card hi)
        omega
      have he : p.failed hx P T = p.chance hx T := by
        unfold full at hnf
        rw [PairPlan.failed,inter_comm T,ite_eq_right hnf]
      rw [he,hz,Nat.cast_zero]
      split <;> linarith
    split
    · rename_i h
      have hh : (2:ℝ) ≤ (T ∩ F).card := by
        exact_mod_cast (show 2 ≤ (T ∩ F).card by obtain ⟨v,hv⟩ := h; omega)
      linarith only [mul_le_mul_of_nonneg_right hh hn,hn']
    have hh : (1:ℝ) ≤ (T ∩ F).card := by exact_mod_cast (show 1 ≤ (T ∩ F).card by omega)
    linarith only [mul_le_mul_of_nonneg_right hh hn,hn']
  rw [μ.expect_add,μ.expect_add,p.chance_mean,μ.expect_mul_left] at hu
  have hmean := g.heavy_mean k K hx hs hS hP hj hd
  rw [BoundaryLaw.hitMean,div_le_iff₀ (by norm_num : (0:ℝ) < 0.115)] at hmean
  have he : μ.expect (fun T => if Even (T ∩ F).card then p.chance hx T else 0) ≤
      0.115 * (1.23 * Charges.m₁ (g.side μ S - 1/2) + 0.023/2) := by
    linarith only [hmean,hu,hf,hp]
  unfold Charges.A
  linarith only [ht,mul_le_mul_of_nonneg_left he
    (show 0 ≤ 2*g.side μ S - 1 by linarith only [hside])]

/-- The lighter-side bound B. The remaining count is a Bernoulli sum
after conditioning on the particular ancestor's exterior test. -/
theorem light_bound (hc : g.A ∪ g.B ⊆ k.U ∪ k.V) (hs : S ⊆ k.U ∨ S ⊆ k.V)
    (hS : cutSum x S ≤ 2.00025) (hside : g.side μ S ≤ 1/2) (hn : S.Nonempty) :
    μ.expect (fun T => if Odd (T ∩ cutEdges S).card then (K.plan hx).chance hx T else 0) ≤
      0.115 * Charges.B (1/2 - g.side μ S) := by
  have ht := g.chance_coin_bound k K hx hc S (by linarith only [hside] :
    g.side μ S ≤ 1 - g.side μ S) le_rfl
  obtain ⟨m,q,hq,hmean,he⟩ := k.odd_representation K hx hs
    (show cutEdges S \ G ⊆ cutEdges S from sdiff_subset)
  have hs' : S ⊆ k.U ∪ k.V :=
    hs.elim (fun h => h.trans subset_union_left) (fun h => h.trans subset_union_right)
  have hl := hx.2.2 S hn (fun e => k.data.root (hs' (e.symm ▸ mem_univ _)))
  have hm := g.side_mass μ hx S
  have hnn := (g.side_range μ hx S).1
  rw [removed_mass] at hmean
  obtain ⟨h₁,h₂⟩ := abs_le.mp hmean
  have hh := Charges.oddProbability_near (fun i _ => hq i)
    (show 1 - g.side μ S ≤ 1 by linarith only [hnn])
    (show |(∑ i, q i) - (1+(1-g.side μ S))| ≤ 0.203 from
      abs_le.mpr ⟨by linarith only [h₁,hm.2,hl],by linarith only [h₂,hm.1,hside,hS]⟩)
  have hsum (F : Labels n) : μ.expect (fun T =>
      if Even (T ∩ F).card then (K.plan hx).chance hx T else 0) +
      μ.expect (fun T => if Odd (T ∩ F).card then (K.plan hx).chance hx T else 0) = 0.115 := by
    rw [← μ.expect_add,← (K.plan hx).chance_mean hx]
    congr 1
    funext T
    by_cases h : Odd (T ∩ F).card <;> simp [← Nat.not_odd_iff_even,h]
  have h := hsum (cutEdges S \ G)
  rw [he] at h
  rw [show -2 * (1 - g.side μ S - 0.203) = -(2*(0.297+(1/2-g.side μ S))) by ring] at hh
  have hh' : 0.115 * (1-(1+Real.exp (-(2*(0.297+(1/2-g.side μ S)))))/2) ≤
      μ.expect (fun T => if Even (T ∩ (cutEdges S \ G)).card then
        (K.plan hx).chance hx T else 0) := by linarith only [hh,h]
  unfold Charges.B
  linarith only [ht,mul_le_mul_of_nonneg_left hh'
    (by linarith only [hside] : 0 ≤ 1 - 2*g.side μ S)]

end RecursiveTSP.Link
