import RecursiveTSP.Side

/-! The actual side probabilities of a separating bundle before and after
the exterior-pair acceptance tests. -/
noncomputable section
namespace RecursiveTSP.Link
open TSPGap Finset Retention Exterior
open scoped Classical
variable {n : ℕ} {x : Sym2 (Fin n) → ℝ} {r : RootEdge n}
  {G H : Labels n} (g : Link x r G) {T R : Labels n} {S S' : Shore n}
  {μ : TreeDist n (r.restrict x)}

def pick (G : Labels n) (S : Shore n) (T : Labels n) : ℝ :=
  ((G ∩ T) ∩ cutEdges S).card

def side (μ : TreeDist n (r.restrict x)) (S : Shore n) :=
  eventInt μ.prob g.success (pick G S) / μ.probEvent g.success

theorem success_estimate (μ : TreeDist n (r.restrict x)) (hx : x ∈ subtourLP n) :
    1 - ((cutSum x g.A-2) + (cutSum x g.B-2) + (cutSum x (g.A ∪ g.B)-2))/2 ≤
      μ.probEvent g.success := by
  have havoid := g.avoid.mono (union_subset_union g.left.inside g.right.inside)
  have ha := failure_of_excess hx μ g.marked.left (havoid.mono subset_union_left)
  have hb := failure_of_excess hx μ g.marked.right (havoid.mono subset_union_right)
  have hc := failure_of_excess hx μ (g.marked.left.mono subset_union_left) havoid
  let miss := fun (U : Shore n) T => if ¬ full U T then (1:ℝ) else 0
  have hm : μ.expect (fun T => (if g.success T then (1:ℝ) else 0) +
      (miss g.A T + miss g.B T + miss (g.A ∪ g.B) T)) ≥ μ.expect (fun _ => 1) := by
    refine avg_mono μ fun T hT => ?_
    by_cases ha : full g.A T <;> by_cases hb : full g.B T <;> by_cases hc : full (g.A ∪ g.B) T <;>
      norm_num [success,μ.support_spanningTree _ hT,miss,ha,hb,hc]
  unfold miss at hm
  rw [μ.expect_add,μ.expect_add,μ.expect_add,avg_indicator,avg_indicator,avg_indicator,
    avg_indicator,μ.expect_const] at hm
  linarith only [hm,ha,hb,hc]

theorem success_lower (μ : TreeDist n (r.restrict x)) (hx : x ∈ subtourLP n) :
    0.9885 ≤ μ.probEvent g.success := by
  linarith only [g.success_estimate μ hx,g.marked.bound₁,g.marked.bound₂,g.marked.joint]

theorem success_positive (μ : TreeDist n (r.restrict x)) (hx : x ∈ subtourLP n) :
    0 < μ.probEvent g.success := lt_of_lt_of_le (by norm_num) (g.success_lower μ hx)

theorem side_range (μ : TreeDist n (r.restrict x)) (hx : x ∈ subtourLP n) (S : Shore n) :
    0 ≤ g.side μ S ∧ g.side μ S ≤ 1 := by
  have hm := g.success_positive μ hx
  refine ⟨div_nonneg ?_ hm.le, (div_le_iff₀ hm).mpr ?_⟩
  · exact sum_nonneg fun T _ => ite_nonneg
      (mul_nonneg (μ.prob_nonneg T) (Nat.cast_nonneg _)) le_rfl
  rw [one_mul,μ.probEvent_eq_sum]
  refine sum_le_sum fun T _ => ?_
  by_cases hT : g.success T
  · simp only [ite_eq_left hT]
    apply mul_le_of_le_one_right (μ.prob_nonneg _)
    have hc := (card_le_card (inter_subset_left (s₁ := G ∩ T) (s₂ := cutEdges S))).trans_eq
      (g.success_one hT)
    unfold pick
    exact_mod_cast hc
  simp [hT]

theorem side_mass (μ : TreeDist n (r.restrict x)) (hx : x ∈ subtourLP n) (S : Shore n) :
    0.9885 * g.side μ S ≤ ∑ e ∈ G ∩ cutEdges S, x e ∧
    (∑ e ∈ G ∩ cutEdges S, x e) ≤ g.side μ S + 0.006 := by
  have hm := g.success_positive μ hx
  have hs := (g.side_range μ hx S).1
  have he : μ.probEvent g.success * g.side μ S = eventInt μ.prob g.success (pick G S) :=
    mul_div_cancel₀ _ hm.ne'
  have hb (F : Labels n) (hf : F ⊆ G) : μ.expectedCard F = ∑ e ∈ F, x e := by
    have h := hf.trans g.inner
    rw [μ.expectedCard_eq_sum (h.trans (internalEdges_subset_edgeFinset _))]
    refine sum_congr rfl fun e he => Function.update_of_ne ?_ _ _
    rintro rfl
    exact (g.avoid.mono (union_subset_union g.left.inside g.right.inside)).1
      ((mem_internalEdges.mp (h he)).2 r.u₀ (by simp [RootEdge.edge]))
  rw [← hb _ inter_subset_left]
  constructor
  · refine (mul_le_mul_of_nonneg_right (g.success_lower μ hx) hs).trans ?_
    rw [he]
    refine sum_le_sum fun T _ => ?_
    split
    · rw [pick,inter_right_comm]
    exact mul_nonneg (μ.prob_nonneg _) (Nat.cast_nonneg _)
  have htail : μ.expectedCard (G ∩ cutEdges S) + μ.probEvent g.success ≤
      eventInt μ.prob g.success (pick G S) + μ.expectedCard G := by
    rw [μ.probEvent_eq_sum,TreeDist.expectedCard,TreeDist.expectedCard,eventInt,
      ← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun T _ => ?_
    by_cases ht : g.success T
    · simp only [ite_eq_left ht,pick,inter_right_comm G T _,g.success_one ht,Nat.cast_one,mul_one]
      exact le_rfl
    simp only [ite_eq_right ht,zero_add,add_zero]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card
      (inter_subset_inter inter_subset_left Subset.rfl))) (μ.prob_nonneg T)
  have hu : μ.probEvent g.success ≤ 1 := by
    rw [← μ.total]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun T _ _ => μ.prob_nonneg T
  rw [← he,hb G Subset.rfl] at htail
  conv at htail => rhs; rhs; rw [g.label]
  linarith only [htail,mul_le_of_le_one_left hs hu,g.success_estimate μ hx,
    bundle_identity x g.marked.sep,g.marked.bound₁,g.marked.bound₂]

theorem side_add (μ : TreeDist n (r.restrict x)) (hx : x ∈ subtourLP n)
    (hd : Disjoint S S') (hg : G ⊆ cutEdges (S ∪ S')) :
    g.side μ S + g.side μ S' = 1 := by
  rw [side,side,← add_div,div_eq_iff (g.success_positive μ hx).ne',one_mul,
    μ.probEvent_eq_sum,eventInt,eventInt,← sum_add_distrib]
  refine sum_congr rfl fun T _ => ?_
  by_cases ht : g.success T
  · obtain ⟨e,he⟩ := card_eq_one.mp (g.success_one ht)
    have he' : e ∈ G := (mem_inter.mp (he.symm ▸ mem_singleton_self e : e ∈ G ∩ T)).1
    have hh : (e ∈ cutEdges S ∧ e ∉ cutEdges S') ∨ (e ∈ cutEdges S' ∧ e ∉ cutEdges S) := by
      obtain ⟨_,u,hu,v,hv,rfl⟩ := mem_filter.mp (hg he')
      have hu' : u ∈ S → u ∉ S' := fun h => disjoint_left.mp hd h
      simp only [mem_union,mem_compl,mem_cutEdges_pair] at hu hv ⊢
      tauto
    rcases hh with ⟨h,h'⟩ | ⟨h,h'⟩ <;> simp [pick,ht,he,h,h',
      singleton_inter_of_notMem]
  simp [ht]

theorem side_independent (hx : x ∈ subtourLP n) (hμ : IsMaxEntropyLimit μ)
    (S : Shore n) (f : Labels n → ℝ)
    (hf : ∀ T R, g.success T → g.success R → T \ G = R \ G → f T = f R) :
    eventInt μ.prob g.success (fun T => pick G S T * f T) =
      g.side μ S * eventInt μ.prob g.success f := by
  apply mul_right_cancel₀ (g.success_positive μ hx).ne'
  rw [g.independent hμ (pick G S) f (fun T R _ _ he => by rw [pick,pick,he]) hf,
    mul_right_comm (g.side _ _),side,div_mul_cancel₀ _ (g.success_positive μ hx).ne']

end RecursiveTSP.Link
