import RecursiveTSP.SideMass

/-!
# Conditional use of the side coin

Given that the union and the children induce trees, the side coin
keeps its original probability even after multiplying by the entire
acceptance weight of an ancestor bundle. An upper bound on all three
rank failures bounds the error when dropping the success condition.
-/
noncomputable section
namespace RecursiveTSP.Link
open TSPGap Finset Retention Exterior
open scoped Classical

variable {n : ℕ} {x : Sym2 (Fin n) → ℝ} {r : RootEdge n}
  {G H : Labels n} (g : Link x r G) {T R : Labels n} {S : Shore n}
  {μ : TreeDist n (r.restrict x)}

theorem same_outside {D : Labels n} (he : T \ G = R \ G) (hd : Disjoint D G) :
    T ∩ D = R ∩ D := by
  ext e
  by_cases h : e ∈ D
  · have hh := Finset.ext_iff.mp he e
    simp [disjoint_left.mp hd h] at hh
    simp [h,hh]
  simp [h]

theorem same_full (ht : g.success T) (hr : g.success R) (he : T \ G = R \ G)
    (hs : g.A ∪ g.B ⊆ S) : full S T ↔ full S R := by
  have hsub := g.inner.trans (internalEdges_mono hs)
  have hd (T : Labels n) : (internalEdges S ∩ T).card =
      (G ∩ T).card + (T ∩ (internalEdges S \ G)).card := by
    rw [inter_comm T,← card_union_of_disjoint
      (show Disjoint (G ∩ T) ((internalEdges S \ G) ∩ T) from
        disjoint_sdiff_self_right.mono inter_subset_left inter_subset_left),
      ← union_inter_distrib_right,union_sdiff_of_subset hsub]
  rw [full,full,hd,hd,g.success_one ht,g.success_one hr,same_outside he sdiff_disjoint]

variable (k : Link x r H) (K : BoundaryLaw μ k.data)

theorem chance_eq (hx : x ∈ subtourLP n)
    (hs : g.A ∪ g.B ⊆ k.U ∪ k.V) (ht : g.success T) (hr : g.success R)
    (he : T \ G = R \ G) : (K.plan hx).chance hx T = (K.plan hx).chance hx R := by
  have hd : Disjoint (cutEdges (k.U ∪ k.V)) G := by
    refine disjoint_left.mpr fun e h₁ h₂ => ?_
    obtain ⟨_,u,_,v,hv,rfl⟩ := mem_filter.mp h₁
    exact mem_compl.mp hv ((mem_internalEdges.mp (internalEdges_mono hs (g.inner h₂))).2 v (by simp))
  have he' : InducesTree (k.U ∪ k.V) T ↔ InducesTree (k.U ∪ k.V) R := by
    have hh (t) (h : IsSpanningTree n t) :
        InducesTree (k.U ∪ k.V) t ↔ full (k.U ∪ k.V) t :=
      (and_iff_right h).symm.trans (inducesTreeOn_iff_card h _)
    rw [hh T ht.1,hh R hr.1,g.same_full ht hr he hs]
  unfold PairPlan.chance PairTest.onTree
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  have hh : (K.plan hx).eligible i j T ↔ (K.plan hx).eligible i j R := by
    change (InducesTree (k.U ∪ k.V) T ∧ T ∩ cutEdges (k.U ∪ k.V) = _) ↔
      (InducesTree (k.U ∪ k.V) R ∧ R ∩ cutEdges (k.U ∪ k.V) = _)
    rw [he',same_outside he hd]
  simp only [hh]

def missed (g : Link x r G) (a : Labels n → ℝ) (T : Labels n) :=
  if g.success T then (0:ℝ) else a T

theorem missed_le (hx : x ∈ subtourLP n) (hs : g.A ∪ g.B ⊆ k.U ∪ k.V) :
    μ.expect (g.missed ((K.plan hx).chance hx)) ≤ 0.115 * 0.0115 := by
  let p := K.plan hx
  have ha := p.failed_le hx K.entropy K.inside g.marked.left (subset_union_left.trans hs)
  have hb := p.failed_le hx K.entropy K.inside g.marked.right (subset_union_right.trans hs)
  have hc := p.failed_le hx K.entropy K.inside (g.marked.left.mono subset_union_left) hs
  refine le_trans (b := μ.expect (fun T => p.failed hx g.A T + p.failed hx g.B T +
      p.failed hx (g.A ∪ g.B) T)) ?_ ?_
  · apply avg_mono
    intro T hT
    have hf (D) : p.failed hx D T = (if full D T then 0 else p.chance hx T) := by
      unfold PairPlan.failed full
      by_cases h : (internalEdges D ∩ T).card + 1 = D.card <;> simp [inter_comm T,h]
    have hp := (p.chance_bounds hx T).1
    change g.missed (p.chance hx) T ≤ _
    rw [missed,success,hf,hf,hf]
    simp only [μ.support_spanningTree T hT,true_and]
    by_cases h₁ : full g.A T <;> by_cases h₂ : full g.B T <;>
      by_cases h₃ : full (g.A ∪ g.B) T <;> simp [h₁,h₂,h₃] <;> linarith only [hp]
  rw [μ.expect_add,μ.expect_add]
  linarith only [ha,hb,hc,g.marked.bound₁,g.marked.bound₂,g.marked.joint]

private theorem difference (ht : g.success T) (S : Shore n) (a b : ℝ) :
    let Y := (T ∩ (cutEdges S \ G)).card
    let f := if Even Y then a else -a
    (if Odd (T ∩ cutEdges S).card then a else 0) =
      (1-b)*a + (2*b-1)*(if Even Y then a else 0) +
      (pick G S T * f + (-b)*f) := by
  have hcnt : (T ∩ cutEdges S).card =
      (T ∩ (cutEdges S \ G)).card + ((G ∩ T) ∩ cutEdges S).card := by
    rw [← card_union_of_disjoint (disjoint_left.mpr (fun e he he' =>
      (mem_sdiff.mp (mem_inter.mp he).2).2 (mem_inter.mp (mem_inter.mp he').1).1))]
    congr 1
    ext e
    simp only [mem_union,mem_inter,mem_sdiff]
    tauto
  have hle := (card_le_card (inter_subset_left (s₁ := G ∩ T) (s₂ := cutEdges S))).trans_eq
    (g.success_one ht)
  dsimp only
  rw [pick,hcnt]
  rcases show ((G ∩ T) ∩ cutEdges S).card = 0 ∨ ((G ∩ T) ∩ cutEdges S).card = 1 by
    omega with h₀ | h₁
  · by_cases hy : Even (T ∩ (cutEdges S \ G)).card
    · simp only [h₀,add_zero,Nat.cast_zero,ite_eq_left hy,ite_eq_right (Nat.not_odd_iff_even.mpr hy)]
      ring
    simp only [h₀,add_zero,Nat.cast_zero,ite_eq_right hy,ite_eq_left (Nat.not_even_iff_odd.mp hy)]
    ring
  simp only [h₁,Nat.odd_add_one,Nat.not_odd_iff_even]
  split <;> push_cast <;> ring

theorem coin_bound (hx : x ∈ subtourLP n) (hμ : IsMaxEntropyLimit μ)
    (S : Shore n) (a : Labels n → ℝ)
    (ha : ∀ T, 0 ≤ a T)
    (he : ∀ T R, g.success T → g.success R → T \ G = R \ G → a T = a R)
    {s : ℝ} (h₁ : g.side μ S ≤ s) (h₂ : 1-g.side μ S ≤ s) :
    μ.expect (fun T => if Odd (T ∩ cutEdges S).card then a T else 0) ≤
      (1-g.side μ S) * μ.expect a + (2*g.side μ S-1) *
        μ.expect (fun T => if Even (T ∩ (cutEdges S \ G)).card then a T else 0) +
      s * μ.expect (g.missed a) := by
  let b := g.side μ S
  let Y T := (T ∩ (cutEdges S \ G)).card
  let f T := if Even (Y T) then a T else -a T
  let d T := if g.success T then pick G S T * f T + (-b)*f T else 0
  have hf : ∀ T R, g.success T → g.success R → T \ G = R \ G → f T = f R := by
    intro T R ht hr h
    dsimp only [f,Y]
    simp only [same_outside h sdiff_disjoint,he T R ht hr h]
  have hzero : μ.expect d = 0 := by
    have hd : μ.expect d = eventInt μ.prob g.success (fun T => pick G S T * f T) +
        (-b)*eventInt μ.prob g.success f := by
      rw [eventInt,eventInt,mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun T _ => ?_
      by_cases h : g.success T <;> simp [d,h]; ring
    rw [hd,g.side_independent hx hμ S f hf]
    unfold b
    ring
  refine le_trans (b := μ.expect (fun T => ((1-b)*a T +
      (2*b-1)*(if Even (Y T) then a T else 0)) + s*g.missed a T + d T)) ?_ ?_
  · apply avg_mono
    intro T _
    by_cases ht : g.success T
    · simp only [missed,d,ite_eq_left ht,mul_zero,add_zero]
      exact (g.difference ht S (a T) b).le
    simp only [missed,d,ite_eq_right ht,add_zero]
    have hx₁ := mul_le_mul_of_nonneg_right h₁ (ha T)
    have hx₂ := mul_le_mul_of_nonneg_right h₂ (ha T)
    unfold b
    split_ifs <;> linarith only [hx₁,hx₂,ha T]
  rw [μ.expect_add,μ.expect_add,μ.expect_add,hzero,add_zero,
    μ.expect_mul_left,μ.expect_mul_left,μ.expect_mul_left]

theorem chance_coin_bound (hx : x ∈ subtourLP n) (hs : g.A ∪ g.B ⊆ k.U ∪ k.V)
    (S : Shore n) {s : ℝ} (h₁ : g.side μ S ≤ s) (h₂ : 1-g.side μ S ≤ s) :
    μ.expect (fun T => if Odd (T ∩ cutEdges S).card then (K.plan hx).chance hx T else 0) ≤
      (1-g.side μ S) * 0.115 + (2*g.side μ S-1) *
        μ.expect (fun T => if Even (T ∩ (cutEdges S \ G)).card
          then (K.plan hx).chance hx T else 0) + s * (0.115 * 0.0115) := by
  have h := g.coin_bound hx K.entropy S ((K.plan hx).chance hx)
    (fun T => ((K.plan hx).chance_bounds hx T).1) (fun _ _ => g.chance_eq k K hx hs) h₁ h₂
  rw [(K.plan hx).chance_mean hx] at h
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (g.missed_le k K hx hs) (by linarith only [h₁,h₂])))

end RecursiveTSP.Link
