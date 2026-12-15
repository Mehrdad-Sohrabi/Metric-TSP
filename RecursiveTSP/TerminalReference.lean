import RecursiveTSP.CleanRouting

/-!
# Unmarked terminal interfaces

An unmarked terminal uses the unique reference-tree edge between the two
parts of its parent. The following bounds cover both the renormalization
for two orientations and the residual payment for just one orientation.
-/

noncomputable section
namespace RecursiveTSP.TerminalReference
open TSPGap Finset Retention
variable {n : ℕ} {c x y : Sym2 (Fin n) → ℝ} {r : RootEdge n} {S P : Shore n}
    {B : Bundles c x} {ν : TreeDist n (referencePoint r x)} {R : Labels n}

/-- All three internal rank tests for an interface. -/
def keep (P S : Shore n) (R : Labels n) : Prop :=
  full P R ∧ full (P \ S) R ∧ full (P ∩ S) R

def probability (ν : TreeDist n y) (P S : Shore n) : ℝ := ν.probEvent (keep P S)

theorem unique_edge (h : keep P S R) : (interface P S ∩ R).card = 1 := by
  have hd : Disjoint (P \ S) (P ∩ S) :=
    disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp ha).2 (mem_inter.mp hb).2
  have hsum := card_internal_union_inter hd R
  rw [sdiff_union_inter] at hsum
  have hc := card_inter_add_card_sdiff P S
  unfold keep full at h
  unfold interface
  omega

/-- Complementary intersections with P induce the same retention event. -/
theorem keep_eq {S' : Shore n} (h : P ∩ S' = P \ S) : keep P S' = keep P S := by
  have hh : P \ S' = P ∩ S := by
    ext v
    have hmem := Finset.ext_iff.mp h v
    simp only [mem_sdiff,mem_inter] at hmem ⊢
    tauto
  funext R
  unfold keep
  rw [h,hh]
  exact propext (and_congr_right fun _ => and_comm)

theorem probability_lower (h : SplitWitness r S P) (hx : x ∈ subtourLP n)
    (ν : TreeDist n (referencePoint r x)) :
    2 - (∑ e ∈ interface P S, x e) - (cutSum x P - 2) ≤ probability ν P S := by
  have hd : Disjoint (P \ S) (P ∩ S) :=
    disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp ha).2 (mem_inter.mp hb).2
  have hm := cutSum_add_cutSum_of_disjoint x hd
  rw [sdiff_union_inter] at hm
  have hs : AvoidsRootEdge r (P \ S) :=
    ⟨fun hv => h.avoid.1 (mem_sdiff.mp hv).1,fun hv => h.avoid.2 (mem_sdiff.mp hv).1⟩
  have ht : AvoidsRootEdge r (P ∩ S) :=
    ⟨fun hv => h.avoid.1 (mem_inter.mp hv).1,fun hv => h.avoid.2 (mem_inter.mp hv).1⟩
  have heq : ν.probEvent (fun R => ¬ keep P S R) = ν.probEvent
      (fun R => ¬full P R ∨ ¬full (P \ S) R ∨ ¬full (P ∩ S) R) :=
    ν.probEvent_congr fun R => by unfold keep; tauto
  have h₁ := ν.probEvent_or_le (fun R => ¬full P R)
    (fun R => ¬full (P \ S) R ∨ ¬full (P ∩ S) R)
  have h₂ := ν.probEvent_or_le (fun R => ¬full (P \ S) R) (fun R => ¬full (P ∩ S) R)
  rw [← heq, ν.probEvent_not (keep P S)] at h₁
  rw [probability,interface,sum_betweenEdges x hd]
  have hy := reference_marginal hx r
  linarith only [hy.failure hx ν h.nonempty h.avoid,hy.failure hx ν h.first hs,
    hy.failure hx ν h.second ht,hm,h₁,h₂]

theorem outside_le (h : SplitWitness r S P) (hx : x ∈ subtourLP n)
    (hP : cutSum x P ≤ 2.003) (hS : cutSum x S ≤ 2.00025)
    (ν : TreeDist n (referencePoint r x)) :
    ∑ e ∈ cutEdges S \ interface P S, x e ≤ probability ν P S + 0.003 + 0.00025 := by
  have he := sum_sdiff (f := x) (interface_subset P S)
  unfold cutSum at hS
  linarith only [he,hS,hP,probability_lower h hx ν]

/-- The unmarked residual compensates for the entire possible deficit of a
one-sided retention event, including when its probability is zero. -/
theorem residual_lower (h : SplitWitness r S P) (hx : x ∈ subtourLP n)
    (hP : cutSum x P ≤ 2.003) (hu : Disjoint (interface P S) B.marked) :
    beta * (0.003+0.00025) ≤ directResidual B S := by
  have hsub : interface P S ⊆ edgeFinset n \ B.marked :=
    fun e he => mem_sdiff.mpr ⟨cutEdges_subset_edgeFinset'' S (interface_subset P S he),
      disjoint_left.mp hu he⟩
  have hr : 0 ≤ residualRate := by norm_num [residualRate,beta]
  calc
    _ = residualRate * (1-0.003/2) := by unfold residualRate; ring
    _ ≤ residualRate * (∑ e ∈ interface P S, x e) := by
      exact mul_le_mul_of_nonneg_left (by linarith only [h.interface_mass hx,hP]) hr
    _ = ∑ e ∈ interface P S, if e ∈ cutEdges S then residualRate * x e else 0 := by
      rw [mul_sum]
      exact sum_congr rfl fun e he => (ite_eq_left (interface_subset P S he)).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun e _ _ =>
      ite_nonneg (mul_nonneg hr (hx.1 e)) le_rfl

theorem pair_probability (h : SplitWitness r S P) (hx : x ∈ subtourLP n)
    (hP : cutSum x P ≤ 2.003) (hJ : (∑ e ∈ interface P S, x e) ≤ 1.00025)
    (ν : TreeDist n (referencePoint r x)) :
    1 - 0.003 - 0.00025 ≤ probability ν P S := by
  linarith only [probability_lower h hx ν,hP,hJ]

/-- With complementary orientations, the interface is part of the mass
between two disjoint small cuts. -/
theorem pair_probability_of_shores {S' : Shore n} (h : SplitWitness r S P)
    (hx : x ∈ subtourLP n) (hP : cutSum x P ≤ 2.003)
    (hS : cutSum x S ≤ 2.00025) (hS' : cutSum x S' ≤ 2.00025)
    (hpair : P ∩ S' = P \ S) (hd : Disjoint S' S) (ha : r.u₀ ∉ S' ∪ S)
    (ν : TreeDist n (referencePoint r x)) :
    1 - 0.003 - 0.00025 ≤ probability ν P S := by
  apply pair_probability h hx hP _ ν
  have hsub : interface P S ⊆ betweenEdges S' S := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      unfold interface at he
      rw [← hpair] at he
      rcases mem_betweenEdges_pair.mp he with ⟨ha,hb⟩ | ⟨hb,ha⟩
      · exact mem_betweenEdges_pair.mpr (.inl ⟨(mem_inter.mp ha).2,(mem_inter.mp hb).2⟩)
      exact mem_betweenEdges_pair.mpr (.inr ⟨(mem_inter.mp hb).2,(mem_inter.mp ha).2⟩)
  have hm := sum_le_sum_of_subset_of_nonneg (f := x) hsub (fun e _ _ => hx.1 e)
  rw [sum_betweenEdges x hd] at hm
  have hne : (S' ∪ S).Nonempty := h.second.mono (inter_subset_right.trans subset_union_right)
  have hl := hx.2.2 _ hne (fun he => ha (he.symm ▸ mem_univ _))
  linarith only [hm,hl,cutSum_add_cutSum_of_disjoint x hd,hS,hS']

/-- A local reference assignment need only name its payment at the lone
interface edge. No compatibility between payments on different reference
outcomes is needed. -/
def bill (B : Bundles c x) (ν : TreeDist n y)
    (g : Sym2 (Fin n) → Labels n → ShorePair n) (T : Labels n) (S : Shore n) : ℝ :=
  ∑ e ∈ edgeFinset n \ B.marked, ν.expect fun R =>
    if e ∈ R then (g e R).bill {e} T S else 0

theorem retained_bill {T : Labels n} {z : ℝ}
    {g : Sym2 (Fin n) → Labels n → ShorePair n}
    (hu : Disjoint (interface P S) B.marked)
    (hg : ∀ R, ν.prob R ≠ 0 → keep P S R → ∀ e ∈ interface P S ∩ R,
      z ≤ (g e R).bill {e} T S) :
    z * probability ν P S ≤ bill B ν g T S := by
  classical
  rw [probability, ← avg_indicator, bill, ← avg_sum ν (edgeFinset n \ B.marked)
    (fun e R => if e ∈ R then (g e R).bill {e} T S else 0)]
  apply avg_mono
  intro R hR
  have hn (e : Sym2 (Fin n)) : 0 ≤ if e ∈ R then (g e R).bill {e} T S else 0 :=
    ite_nonneg ((g e R).bill_nn _ _ _) le_rfl
  split
  · rename_i hk
    obtain ⟨e,he⟩ := card_pos.mp (show 0 < (interface P S ∩ R).card by rw [unique_edge hk]; decide)
    have he' := (mem_inter.mp he).1
    have hmem : e ∈ edgeFinset n \ B.marked := mem_sdiff.mpr
      ⟨cutEdges_subset_edgeFinset'' S (interface_subset P S he'),disjoint_left.mp hu he'⟩
    refine le_trans ?_ (single_le_sum (fun e _ => hn e) hmem)
    rw [ite_eq_left (mem_inter.mp he).2]
    exact hg R hR hk e he
  exact sum_nonneg (fun e _ => hn e)

/-- Full recovery of the discount on a two-orientation group after
renormalizing by its retention probability. -/
theorem pair_bill {T : Labels n} {z : ℝ}
    {g : Sym2 (Fin n) → Labels n → ShorePair n}
    (hu : Disjoint (interface P S) B.marked)
    (hπ : 1 - 0.003 - 0.00025 ≤ probability ν P S)
    (hg : ∀ R, ν.prob R ≠ 0 → keep P S R → ∀ e ∈ interface P S ∩ R,
      z / probability ν P S ≤ (g e R).bill {e} T S) : z ≤ bill B ν g T S := by
  have he := retained_bill hu hg
  rwa [div_mul_cancel₀ _ (by linarith)] at he

/-- For a one-sided group, d is the mass of nonexceptional contributing
labels and b the mass of exceptional labels. -/
theorem single_bill {T : Labels n} {d b z w : ℝ}
    {g : Sym2 (Fin n) → Labels n → ShorePair n}
    (h : SplitWitness r S P) (hx : x ∈ subtourLP n) (hP : cutSum x P ≤ 2.003)
    (hS : cutSum x S ≤ 2.00025) (hu : Disjoint (interface P S) B.marked)
    (hm : d + b ≤ ∑ e ∈ cutEdges S \ interface P S, x e) (hb : b ≤ 0.003 + 0.00025)
    (hz : 0 ≤ z) (hz' : z ≤ beta) (hw : w ≤ d*z + b*beta)
    (hg : ∀ R, ν.prob R ≠ 0 → keep P S R → ∀ e ∈ interface P S ∩ R,
      z ≤ (g e R).bill {e} T S) :
    w ≤ bill B ν g T S + directResidual B S := by
  refine le_trans ?_ (add_le_add (retained_bill hu hg) (residual_lower h hx hP hu))
  have ht := hm.trans (outside_le h hx hP hS ν)
  linarith only [hw,mul_le_mul_of_nonneg_right ht hz,
    mul_le_mul_of_nonneg_left hz' (sub_nonneg.mpr hb)]

/-- The larger multiplier of a two-sided group is divided by the same
retention probability on both sides. -/
theorem pair_mean {μ : TreeDist n y} {g : ShorePair n} {w : ℝ}
    (hπ : 1 - 0.003 - 0.00025 ≤ probability ν P S)
    (hw : Charges.TerminalCases w)
    (he : μ.expect (fun T => probability ν P S * g.peak T) ≤ beta*0.115*w) :
    ∃ z, UnmarkedEstimate z ∧ μ.expect g.peak ≤ beta*0.115*z := by
  have hpos : 0 < probability ν P S := by linarith
  rw [μ.expect_mul_left] at he
  have hn : 0 ≤ μ.expect g.peak :=
    sum_nonneg fun T _ => mul_nonneg (μ.prob_nonneg T) (g.peak_nn T)
  have hw' : 0 ≤ w := nonneg_of_mul_nonneg_right
    ((mul_nonneg hpos.le hn).trans he) (mul_pos beta_pos (by norm_num))
  refine ⟨w / probability ν P S, .inr ⟨w,hw,?_⟩,?_⟩
  · refine le_trans (mul_le_mul_of_nonneg_right hπ (div_nonneg hw' hpos.le)) ?_
    exact le_of_eq (mul_div_cancel₀ _ hpos.ne')
  rw [← mul_div_assoc,le_div_iff₀ hpos,mul_comm]
  exact he

/-- Single-sided groups use the ratio of nonexceptional discount to
nonexceptional mass. A zero denominator gives a zero multiplier. -/
theorem single_mean {μ : TreeDist n y} {g : ShorePair n}
    (hx : x ∈ subtourLP n) (D : Labels n) (a : Sym2 (Fin n) → Labels n → ℝ)
    (hpeak : ∀ T, μ.prob T ≠ 0 → g.peak T ≤
      (∑ e ∈ D, beta * x e * a e T) / (∑ e ∈ D, x e))
    (hodd : ∀ e ∈ D, μ.expect (a e) ≤ 0.115 * 0.63) :
    ∃ z, UnmarkedEstimate z ∧ μ.expect g.peak ≤ beta*0.115*z := by
  refine ⟨0.63,.inl le_rfl,(avg_mono μ hpeak).trans ?_⟩
  have hd : 0 ≤ ∑ e ∈ D, x e := sum_nonneg fun e _ => hx.1 e
  rcases hd.eq_or_lt with hz | hp
  · simp only [← hz, div_zero, μ.expect_const]
    exact mul_nonneg (mul_nonneg beta_pos.le (by norm_num)) (by norm_num)
  simp only [div_eq_inv_mul]
  rw [μ.expect_mul_left, avg_sum μ D (fun e T => beta*x e*a e T)]
  rw [inv_mul_le_iff₀ hp]
  rw [sum_mul]
  refine sum_le_sum fun e he => ?_
  rw [μ.expect_mul_left]
  exact (mul_le_mul_of_nonneg_left (hodd e he) (mul_nonneg beta_pos.le (hx.1 e))).trans_eq
    (by ring)

end RecursiveTSP.TerminalReference
