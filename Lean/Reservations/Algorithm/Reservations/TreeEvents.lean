import Reservations.Trees
import TSPGap.TreeFace
import TSPGap.FederMihail

/-!
# Induced trees and exterior attachments

Finite samples are the spanning trees after removing the last city. The
event on a nonempty subset of these cities is actual induced connectivity.
Its lower probability bound uses the original subtour vector.
-/

namespace Reservations.Exterior.Trees
open TSPGap Finset Filter Topology

variable {n : ℕ} {x : Edge (n+1) → ℝ}

noncomputable def excess (x : Edge (n+1) → ℝ) (P : Finset (Fin n)) :=
  cutSum x (P.image Fin.castSucc) - 2

theorem internal_mean (hx : x ∈ subtourLP (n+1)) (μ : TreeDist n (internal x))
    (P : Finset (Fin n)) (hP : P.Nonempty) :
    μ.expectedCard (internalEdges P) = ((P.card-1 : ℕ) : ℝ) - excess x P / 2 := by
  have hp : 1 ≤ P.card := card_pos.mpr hP
  rw [μ.expectedCard_eq_sum (internalEdges_subset_edgeFinset P)]
  change (∑ e ∈ insideEdges P, internal x e) = _
  rw [inside_sum, sum_insideEdges_eq hx, card_image_of_injective _ (Fin.castSucc_injective n),
      Nat.cast_sub hp, Nat.cast_one, excess]
  ring

theorem tree_event_card {P : Finset (Fin n)} (hP : P.Nonempty)
    {T : Finset (Edge n)} (hT : IsSpanningTree n T) :
    InducesTreeOn P T ↔ (internalEdges P ∩ T).card = P.card-1 := by
  rw [inducesTreeOn_iff_card hT]
  have := card_pos.mpr hP
  omega

theorem internal_probability (hx : x ∈ subtourLP (n+1)) (μ : TreeDist n (internal x))
    (P : Finset (Fin n)) (hP : P.Nonempty) :
    1 - excess x P / 2 ≤ μ.probEvent (InducesTreeOn P) := by
  classical
  have hsup (T) (hT : μ.prob T ≠ 0) :
      (internalEdges P ∩ T).card ≤ P.card - 1 := by
    have := card_internal_inter_add_one_le (μ.support_spanningTree T hT) hP
    omega
  have h := μ.probEvent_card_eq_of_expected hsup (internal_mean hx μ P hP).ge
  apply h.trans_eq
  rw [probEvent_filter, probEvent_filter, sum_filter, sum_filter]
  refine sum_congr rfl fun T _ => ?_
  by_cases ht : μ.prob T = 0
  · simp [ht]
  · by_cases hc : (internalEdges P ∩ T).card = P.card - 1 <;>
      simp [tree_event_card hP (μ.support_spanningTree T ht), hc]

theorem tree_probability_pos (hx : x ∈ subtourLP (n+1)) (μ : TreeDist n (internal x))
    (P : Finset (Fin n)) (hP : P.Nonempty) (he : excess x P < 2) :
    0 < μ.probEvent (InducesTreeOn P) := by
  linarith only [internal_probability hx μ P hP,he]

/-- Unconditional union bound. In particular this applies to two disjoint
witness sets, without any assumption of independence between their events. -/
theorem joint_probability (hx : x ∈ subtourLP (n+1)) (μ : TreeDist n (internal x))
    (P Q : Finset (Fin n)) (hP : P.Nonempty) (hQ : Q.Nonempty) :
    1 - (excess x P + excess x Q) / 2 ≤
      μ.probEvent (fun T => InducesTreeOn P T ∧ InducesTreeOn Q T) := by
  classical
  have h : μ.probEvent (InducesTreeOn P) + μ.probEvent (InducesTreeOn Q) ≤
      1 + μ.probEvent (fun T => InducesTreeOn P T ∧ InducesTreeOn Q T) := by
    rw [probEvent_filter, probEvent_filter, probEvent_filter, sum_filter,
        sum_filter, sum_filter, ← μ.total, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    intro T _
    by_cases hp : InducesTreeOn P T <;> by_cases hq : InducesTreeOn Q T <;>
      simp [hp,hq,μ.prob_nonneg T]
  linarith only [h, internal_probability hx μ P hP, internal_probability hx μ Q hQ]

section Marginals
variable {y : Edge n → ℝ} (μ : TreeDist n y) (P : Finset (Fin n))

/-- Conditional probability that a label belongs to the tree. -/
noncomputable def conditionalEdge (e : Edge n) : ℝ :=
  μ.probEvent (fun T => e ∈ T ∧ InducesTreeOn P T) / μ.probEvent (InducesTreeOn P)

noncomputable def edgeMean (e : Edge n) : ℝ :=
  μ.probEvent (fun T => e ∈ T)

private theorem on_support {A B : Finset (Edge n) → Prop}
    (hab : ∀ T, IsSpanningTree n T → (A T ↔ B T)) :
    μ.probEvent A = μ.probEvent B := by
  classical
  rw [probEvent_filter, probEvent_filter, sum_filter, sum_filter]
  refine sum_congr rfl fun T _ => ?_
  by_cases ht : μ.prob T = 0
  · simp [ht]
  · by_cases hc : B T <;> simp [hab T (μ.support_spanningTree T ht), hc]

private theorem edge_dep (e : Edge n) :
    EventDependsOn (fun T => e ∈ T) {e} := by
  intro S T h
  have he : e ∈ S ∩ ({e} : Finset (Edge n)) ↔ e ∈ T ∩ ({e} : Finset (Edge n)) := by rw [h]
  simpa using he

private theorem outside_decrease (hμ : IsMaxEntropyLimit μ)
    (hP : P.Nonempty) (hp : 0 < μ.probEvent (InducesTreeOn P))
    (e : Edge n) (he : e ∉ internalEdges P) :
    conditionalEdge μ P e ≤ edgeMean μ e := by
  let B := fun T : Finset (Edge n) => P.card-1 ≤ (T ∩ internalEdges P).card
  have hb (T : Finset (Edge n)) (ht : IsSpanningTree n T) : B T ↔ InducesTreeOn P T := by
    unfold B
    rw [inter_comm, tree_event_card hP ht]
    have := card_internal_inter_add_one_le ht hP
    omega
  have hmono : Monotone B := fun _ _ h h' =>
    le_trans h' (card_le_card (inter_subset_inter h Subset.rfl))
  have hdep : EventDependsOn B (internalEdges P) := by
    intro S T h; unfold B; rw [h]
  have hnc := hμ.negAssoc_increasing (fun _ _ h he => h he) hmono (edge_dep e) hdep
    (disjoint_singleton_left.mpr he)
  rw [on_support μ (fun T ht => and_congr_right fun _ => hb T ht), on_support μ hb] at hnc
  exact (div_le_iff₀ hp).mpr hnc

private theorem inside_increase (hμ : IsMaxEntropyLimit μ)
    (hP : P.Nonempty) (hp : 0 < μ.probEvent (InducesTreeOn P))
    (e : Edge n) (he : e ∈ internalEdges P) :
    edgeMean μ e ≤ conditionalEdge μ P e := by
  let B := fun T : Finset (Edge n) =>
    (T ∩ (internalEdges P)ᶜ).card + (P.card-1) ≤ n-1
  have hb (T : Finset (Edge n)) (ht : IsSpanningTree n T) : B T ↔ InducesTreeOn P T := by
    have hcard : (T ∩ internalEdges P).card + (T ∩ (internalEdges P)ᶜ).card = n-1 := by
      rw [← card_union_of_disjoint (Disjoint.mono inter_subset_right inter_subset_right
        (disjoint_compl_right (a := internalEdges P))), ← inter_union_distrib_left,
        union_compl, inter_univ, ht.2.1]
    unfold B
    rw [tree_event_card hP ht, inter_comm (internalEdges P) T]
    have h := card_internal_inter_add_one_le ht hP
    rw [inter_comm] at h
    omega
  have hanti : Antitone B := fun _ _ h h' =>
    le_trans (Nat.add_le_add_right (card_le_card (inter_subset_inter h Subset.rfl)) _) h'
  have hdep : EventDependsOn B (internalEdges P)ᶜ := by
    intro S T h; unfold B; rw [h]
  have hnc := hμ.posAssoc_increasing_decreasing (fun _ _ h he => h he) hanti
    (edge_dep e) hdep (disjoint_singleton_left.mpr (by simp [he]))
  rw [on_support μ (fun T ht => and_congr_right fun _ => hb T ht), on_support μ hb] at hnc
  exact (le_div_iff₀ hp).mpr hnc

theorem edge_total (D : Finset (Edge n)) :
    ∑ e ∈ D, edgeMean μ e = μ.expectedCard D := by
  classical
  unfold edgeMean TreeDist.expectedCard
  simp_rw [probEvent_filter, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun T _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, filter_mem_eq_inter, mul_comm]

theorem conditioned_total (hp : 0 < μ.probEvent (InducesTreeOn P))
    (D : Finset (Edge n)) (k : ℕ)
    (hk : ∀ T, InducesTreeOn P T → (D ∩ T).card = k) :
    ∑ e ∈ D, conditionalEdge μ P e = k := by
  classical
  unfold conditionalEdge
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [← div_eq_mul_inv, div_eq_iff hp.ne']
  simp_rw [probEvent_filter, sum_filter]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun T _ => ?_
  by_cases hT : InducesTreeOn P T
  · simp only [hT, and_true, ite_true]
    rw [← sum_filter, sum_const, nsmul_eq_mul, filter_mem_eq_inter, hk T hT]
  · simp [hT]

theorem all_mean : ∑ e, edgeMean μ e = ((n-1 : ℕ) : ℝ) := by
  rw [edge_total, TreeDist.expectedCard]
  calc
    _ = ∑ T, μ.prob T * ((n-1 : ℕ) : ℝ) := by
      apply sum_congr rfl
      intro T _
      by_cases hT : μ.prob T = 0
      · simp [hT]
      · rw [univ_inter, (μ.support_spanningTree T hT).2.1]
    _ = _ := by rw [← sum_mul, μ.total, one_mul]

end Marginals

theorem conditional_shift (hx : x ∈ subtourLP (n+1)) (μ : TreeDist n (internal x))
    (hμ : IsMaxEntropyLimit μ) (P : Finset (Fin n)) (hP : P.Nonempty)
    (hp : 0 < μ.probEvent (InducesTreeOn P)) :
    (∀ e ∈ internalEdges P, edgeMean μ e ≤ conditionalEdge μ P e) ∧
    (∀ e ∉ internalEdges P, conditionalEdge μ P e ≤ edgeMean μ e) ∧
    (∑ e ∈ internalEdges P, (conditionalEdge μ P e - edgeMean μ e)) = excess x P / 2 ∧
    (∑ e ∈ (internalEdges P)ᶜ, (edgeMean μ e - conditionalEdge μ P e)) = excess x P / 2 := by
  have hcont := conditioned_total μ P hp (internalEdges P) (P.card-1)
    (fun T ht => (tree_event_card hP ht.1).mp ht)
  have hmass := conditioned_total μ P hp univ (n-1) (fun T ht => by rw [univ_inter,ht.1.2.1])
  have hm := (edge_total μ (internalEdges P)).trans (internal_mean hx μ P hP)
  refine ⟨inside_increase μ P hμ hP hp, outside_decrease μ P hμ hP hp, ?_, ?_⟩
  · rw [sum_sub_distrib, hm, hcont]; ring
  · have h1 := (sum_add_sum_compl (internalEdges P) (edgeMean μ)).trans (all_mean μ)
    have h2 := (sum_add_sum_compl (internalEdges P) (conditionalEdge μ P)).trans hmass
    rw [sum_sub_distrib]
    linarith only [h1,h2,hm,hcont]

/-- The two fresh root labels are independent of internal connectivity.
The conditional mean therefore changes only on nonroot crossing labels. -/
noncomputable def exitMean (x : Edge (n+1) → ℝ) (μ : TreeDist n (internal x))
    (P : Finset (Fin n)) :=
  cutSum x (P.image Fin.castSucc) -
    ∑ e ∈ cutEdges P, (edgeMean μ e - conditionalEdge μ P e)

theorem attachment_interval (hx : x ∈ subtourLP (n+1)) (μ : TreeDist n (internal x))
    (hμ : IsMaxEntropyLimit μ) (P : Finset (Fin n)) (hP : P.Nonempty)
    (he : excess x P < 2) :
    2 + excess x P / 2 ≤ exitMean x μ P ∧ exitMean x μ P ≤ 2 + excess x P := by
  obtain ⟨_,hdec,_,htot⟩ := conditional_shift hx μ hμ P hP (tree_probability_pos hx μ P hP he)
  have hsub : cutEdges P ⊆ (internalEdges P)ᶜ := by
    intro e het
    rw [mem_compl]
    intro hi
    obtain ⟨u,_,v,hv,rfl⟩ := (mem_filter.mp het).2
    exact (mem_compl.mp hv) ((mem_internalEdges.mp hi).2 v (Sym2.mem_mk_right u v))
  have h0 : 0 ≤ ∑ e ∈ cutEdges P, (edgeMean μ e - conditionalEdge μ P e) :=
    sum_nonneg fun e he => sub_nonneg.mpr (hdec e (mem_compl.mp (hsub he)))
  have h1 : ∑ e ∈ cutEdges P, (edgeMean μ e - conditionalEdge μ P e) ≤ excess x P / 2 :=
    (sum_le_sum_of_subset_of_nonneg hsub (fun e he _ =>
      sub_nonneg.mpr (hdec e (mem_compl.mp he)))).trans_eq htot
  unfold exitMean
  unfold excess at *
  constructor <;> linarith only [h0,h1]

/-- The hypotheses of the conditional estimates are simultaneously
realizable at every feasible LP point. -/
theorem exterior_events (hn : 2 ≤ n) (hx : x ∈ subtourLP (n+1)) :
    ∃ μ : TreeDist n (internal x), IsMaxEntropyLimit μ ∧ TreeCondIndep μ.prob ∧
      ∀ P : Finset (Fin n), P.Nonempty →
        1 - excess x P / 2 ≤ μ.probEvent (InducesTreeOn P) ∧
        (excess x P < 2 →
          2 + excess x P / 2 ≤ exitMean x μ P ∧ exitMean x μ P ≤ 2 + excess x P) := by
  obtain ⟨μ₀⟩ := exists_treeDist_of_inTreePolytope hn (internal_polytope hx)
  obtain ⟨μ,hμ⟩ := exists_maxEntropyLimit hn μ₀
  exact ⟨μ,hμ,hμ.treeCondIndep, fun P hP =>
    ⟨internal_probability hx μ P hP, attachment_interval hx μ hμ P hP⟩⟩

end Reservations.Exterior.Trees

namespace Reservations.Exterior.Trees
open TSPGap Finset Filter Topology
variable {n : ℕ} {x : Edge (n+1) → ℝ}

theorem map_cut_edge (P : Finset (Fin n)) (e : Edge n) :
    Sym2.map Fin.castSucc e ∈ cutEdges (P.image Fin.castSucc) ↔ e ∈ cutEdges P := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [Sym2.map_mk, mem_cutEdges_pair, mem_cutEdges_pair]
    simp

/-- Indicator of a crossing in the original graph. For a root label, this
tests whether its nonroot end is in P. -/
noncomputable def crossing (P : Finset (Fin n)) (e : Edge (n+1)) : ℝ :=
  if e ∈ cutEdges (P.image Fin.castSucc) then 1 else 0

theorem cut_sum_identity {m : ℕ} (y : Edge m → ℝ) (P : Finset (Fin m)) :
    (∑ e ∈ edgeFinset m, if e ∈ cutEdges P then y e else 0) = cutSum y P := by
  rw [← sum_filter]
  have hf : (edgeFinset m).filter (fun e => e ∈ cutEdges P) = cutEdges P := by
    ext e
    exact ⟨fun h => (mem_filter.mp h).2,
      fun h => mem_filter.mpr ⟨cutEdges_subset_edgeFinset P h,h⟩⟩
  rw [hf]; rfl

/-- The conditional exit count is the sum of the conditional internal-tree
cut marginals plus the two independent root attachment probabilities. -/
theorem exitMean_eq (hx : x ∈ subtourLP (n+1)) (μ : TreeDist n (internal x))
    (P : Finset (Fin n)) :
    exitMean x μ P = (∑ e ∈ cutEdges P, conditionalEdge μ P e) +
      2 * (rootLaw hx).avg (fun a => crossing P a.val) := by
  have base := split_sum (fun e => crossing P e * x e)
  have full : (∑ e ∈ edgeFinset (n+1), crossing P e * x e) =
      cutSum x (P.image Fin.castSucc) := by
    simp only [crossing, ite_mul, one_mul, zero_mul]
    exact cut_sum_identity _ _
  have inside : (∑ e ∈ edgeFinset n, internal (fun e => crossing P e * x e) e) =
      cutSum (internal x) P := by
    simp only [internal, crossing, map_cut_edge, ite_mul, one_mul, zero_mul]
    exact cut_sum_identity (internal x) P
  have old : ∑ e ∈ cutEdges P, edgeMean μ e = cutSum (internal x) P := by
    rw [edge_total, μ.expectedCard_eq_sum (cutEdges_subset_edgeFinset P)]
    rfl
  rw [inside, full] at base
  rw [exitMean, sum_sub_distrib, old, root_mean hx (crossing P)]
  linarith only [base]

/-- Every positive product-weight tree law can be expressed by log scores. -/
theorem lambda_as_product [Nonempty (Sample n)] {y : Edge n → ℝ}
    (ν : TreeDist n y) (hv : IsLambdaUniform ν) :
    ∃ u : Edge n → ℝ, Law.productLaw (flag n) u = asLaw ν := by
  obtain ⟨a,ha,Z,hz,hw⟩ := hv
  let u := fun e => Real.log (a e)
  have h (T : Sample n) : Real.exp (Law.logScore (flag n) u T) = (asLaw ν).mass T * Z := by
    rw [flag_score, Real.exp_sum]
    change _ = ν.prob T.val * Z
    rw [hw _ (mem_treeFamily.mp T.property), div_mul_cancel₀ _ hz.ne']
    exact prod_congr rfl fun e _ => Real.exp_log (ha e)
  have hpart : Law.partition (Law.logScore (flag n) u) = Z := by
    unfold Law.partition
    simp_rw [h]
    rw [← sum_mul, (asLaw ν).normalized, one_mul]
  refine ⟨u, ?_⟩
  suffices he : (Law.productLaw (flag n) u).mass = (asLaw ν).mass by
    exact Law.mk.injEq _ _ _ _ _ _ |>.mpr he
  funext T
  change Real.exp (Law.logScore (flag n) u T) / Law.partition (Law.logScore (flag n) u) = _
  rw [h, hpart, mul_div_cancel_right₀ _ hz.ne']

/-- Convert the max-entropy witness to the limit needed by the quantitative
adjustment theorem. No positivity assumption on limiting edge masses. -/
theorem max_entropy_sequence [Nonempty (Sample n)] {y : Edge n → ℝ}
    (μ : TreeDist n y) (hμ : IsMaxEntropyLimit μ) :
    ∃ v : ℕ → Edge n → ℝ, ∀ T : Sample n,
      Tendsto (fun k => (Law.productLaw (flag n) (v k)).mass T) atTop
        (𝓝 ((asLaw μ).mass T)) := by
  have ha (k : ℕ) : ∃ u : Edge n → ℝ, ∀ T : Sample n,
      |(Law.productLaw (flag n) u).mass T - (asLaw μ).mass T| ≤ 1 / ((k:ℝ)+1) := by
    obtain ⟨y,ν,hν,happrox⟩ := hμ (1 / ((k:ℝ)+1)) (by positivity)
    obtain ⟨u,hu⟩ := lambda_as_product ν hν
    refine ⟨u, ?_⟩
    rw [hu]
    exact fun T => happrox T.val
  choose v hv using ha
  refine ⟨v, ?_⟩
  intro T
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlim : Tendsto (fun k : ℕ => (1:ℝ) / ((k:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  exact (hlim.eventually (gt_mem_nhds hε)).mono fun k hk => by
    rw [Real.dist_eq]
    exact (hv k T).trans_lt hk
end Reservations.Exterior.Trees

namespace Reservations.Exterior.Trees
open TSPGap Finset
variable {n : ℕ}

/-- The very same limiting distribution used in the conditional estimates
admits a bounded history of single-edge weight divisions. In particular,
the fit need not switch to a different law with the same marginals. -/
theorem fit_max_entropy (hn : 2 ≤ n) {y : Edge n → ℝ}
    (μ : TreeDist n y) (hμ : IsMaxEntropyLimit μ)
    (α : ℝ) (ha : 0 < α) (ha1 : α ≤ 1) (b : ℕ)
    (hb : (Fintype.card (Edge n) : ℝ) * Real.log 2 < b * (α^2 / 4)) :
    letI := sample_nonempty hn
    ∃ l : List (Edge n), Law.Valid (asLaw μ) (Law.feature (flag n)) α l ∧
      l.length < b ∧
      (∀ T, ∃ k : ℕ, k < b ∧ Real.exp (Law.score (Law.feature (flag n)) α l T) =
        ((1+α)⁻¹)^k) ∧
      (Law.gibbs (Law.score (Law.feature (flag n)) α l)).tv (asLaw μ) ≤
        (Fintype.card (Edge n) : ℝ)^2 * α := by
  let _ := sample_nonempty hn
  let _ : Nonempty (Edge n) := ⟨s((⟨0,by omega⟩ : Fin n), (⟨1,by omega⟩ : Fin n))⟩
  obtain ⟨v,hl⟩ := max_entropy_sequence μ hμ
  obtain ⟨l,hv,hlen,_,hl1,hpow⟩ :=
    (asLaw μ).fit (Law.feature (flag n)) (Law.feature_binary (flag n) flag_binary)
      (n-1 : ℕ) (Law.feature_total (flag n) (n-1) flag_total) (sample_bound n)
      α ha ha1 b hb
  refine ⟨l,hv,hlen,hpow,?_⟩
  obtain ⟨u,hu⟩ := Law.score_is_product (flag n) α l
  rw [hu] at hl1 ⊢
  have ht := Law.variation_to_ideal (flag n) (n-1) flag_total
    (edge_anticorrelation hn) (asLaw μ) v hl u
  refine ht.trans ((mul_le_mul_of_nonneg_left hl1 (by positivity)).trans ?_)
  let m := Fintype.card (Edge n)
  have hm : ((m - 1 : ℕ) : ℝ) ≤ m := Nat.cast_le.mpr (Nat.sub_le _ 1)
  calc
    _ ≤ (m:ℝ) / 2 * (2 * m * α) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hm (by norm_num)) (by positivity)
    _ = _ := by unfold m; ring
end Reservations.Exterior.Trees

namespace Reservations.Exterior.Trees
open TSPGap Finset
variable {n : ℕ} {x : Edge (n+1) → ℝ}

/-- The increase in the mean number of internal labels touching a given child. -/
noncomputable def touchingGain (μ : TreeDist n (internal x))
    (P U : Finset (Fin n)) :=
  ∑ e ∈ internalEdges P \ internalEdges (P \ U), (conditionalEdge μ P e - edgeMean μ e)

/-- The expected number of repairs on the opposite shore, computed as its
tree rank minus the sum of its conditional edge marginals. -/
noncomputable def repairs (μ : TreeDist n (internal x))
    (P U : Finset (Fin n)) : ℝ :=
  (((P \ U).card - 1 : ℕ) : ℝ) - ∑ e ∈ internalEdges (P \ U), conditionalEdge μ P e

theorem child_cut (x : Edge (n+1) → ℝ) (P U : Finset (Fin n)) (hu : U ⊆ P) :
    excess x U + excess x P + 2 =
      2 * pairSum x (U.image Fin.castSucc) (P.image Fin.castSucc)ᶜ + excess x (P \ U) := by
  have hdis : Disjoint (U.image Fin.castSucc) (P.image Fin.castSucc)ᶜ := by
    apply disjoint_left.mpr
    intro i hi hi'
    exact (mem_compl.mp hi') (image_subset_image hu hi)
  have he : (U.image Fin.castSucc) ∪ (P.image Fin.castSucc)ᶜ =
      ((P \ U).image Fin.castSucc)ᶜ := by
    rw [image_sdiff P U (Fin.castSucc_injective n)]
    ext i
    simp only [mem_union, mem_compl, mem_sdiff]
    tauto
  have hc := cutSum_add_cutSum_of_disjoint x hdis
  rw [he, cutSum_compl, cutSum_compl] at hc
  unfold excess
  linarith only [hc]

/-- The child score identity m = 1 - b + X with X = uᵢ + e(i)/2. -/
theorem repair_mean (hx : x ∈ subtourLP (n+1)) (μ : TreeDist n (internal x))
    (hμ : IsMaxEntropyLimit μ) (P U : Finset (Fin n))
    (hu : U ⊆ P) (ho : (P \ U).Nonempty) (he : excess x P < 2) :
    0 ≤ touchingGain μ P U ∧ touchingGain μ P U ≤ excess x P / 2 ∧
      repairs μ P U =
        1 - pairSum x (U.image Fin.castSucc) (P.image Fin.castSucc)ᶜ +
        (touchingGain μ P U + excess x U / 2) := by
  have hP : P.Nonempty := ho.mono sdiff_subset
  have hsub : internalEdges (P \ U) ⊆ internalEdges P := internalEdges_mono sdiff_subset
  obtain ⟨hi,_,htot,_⟩ := conditional_shift hx μ hμ P hP (tree_probability_pos hx μ P hP he)
  have h0 : 0 ≤ touchingGain μ P U :=
    sum_nonneg fun e he => sub_nonneg.mpr (hi e (mem_sdiff.mp he).1)
  have h1 : touchingGain μ P U ≤ excess x P / 2 :=
    (sum_le_sum_of_subset_of_nonneg (show internalEdges P \ internalEdges (P \ U) ⊆
      internalEdges P from sdiff_subset) (fun e he _ => sub_nonneg.mpr (hi e he))).trans_eq htot
  refine ⟨h0,h1,?_⟩
  unfold repairs touchingGain
  rw [sum_sdiff_eq_sub hsub, htot, sum_sub_distrib, edge_total, internal_mean hx μ _ ho]
  linarith only [child_cut x P U hu]

end Reservations.Exterior.Trees

namespace Reservations.Exterior.Trees
open TSPGap Finset
variable {n : ℕ} {x : Edge (n+1) → ℝ}

private theorem two_ends (P : Finset (Fin n)) (C : Finset (Finset (Fin n)))
    (hd : ∀ A ∈ C, ∀ B ∈ C, A ≠ B → Disjoint A B)
    (e : Edge n) (he : e ∈ internalEdges P) :
    (C.filter fun U => e ∉ internalEdges (P \ U)).card ≤ 2 := by
  have hpoint (u : Fin n) : (C.filter fun U => u ∈ U).card ≤ 1 := by
    apply card_le_one.mpr
    intro A hA B hB
    obtain ⟨ha,hua⟩ := mem_filter.mp hA
    obtain ⟨hb,hub⟩ := mem_filter.mp hB
    by_contra hne
    exact disjoint_left.mp (hd A ha B hb hne) hua hub
  induction e using Sym2.ind with
  | _ u v =>
    have hs : (C.filter fun U => s(u,v) ∉ internalEdges (P \ U)) ⊆
        (C.filter fun U => u ∈ U) ∪ (C.filter fun U => v ∈ U) := by
      intro U hU
      obtain ⟨hc,hn⟩ := mem_filter.mp hU
      obtain ⟨huv,hu,hv⟩ := mem_internalEdges_pair.mp he
      by_cases h : u ∈ U
      · exact mem_union_left _ (mem_filter.mpr ⟨hc,h⟩)
      by_cases h' : v ∈ U
      · exact mem_union_right _ (mem_filter.mpr ⟨hc,h'⟩)
      exact (hn (mem_internalEdges_pair.mpr
        ⟨huv, mem_sdiff.mpr ⟨hu,h⟩, mem_sdiff.mpr ⟨hv,h'⟩⟩)).elim
    exact (card_le_card hs).trans
      ((card_union_le _ _).trans (Nat.add_le_add (hpoint u) (hpoint v)))

/-- Each internal gain is counted at most twice among disjoint children. -/
theorem touching_gain_sum (hx : x ∈ subtourLP (n+1)) (μ : TreeDist n (internal x))
    (hμ : IsMaxEntropyLimit μ) (P : Finset (Fin n)) (hP : P.Nonempty)
    (he : excess x P < 2) (C : Finset (Finset (Fin n)))
    (hd : ∀ A ∈ C, ∀ B ∈ C, A ≠ B → Disjoint A B) :
    ∑ U ∈ C, touchingGain μ P U ≤ excess x P := by
  obtain ⟨hi,_,htot,_⟩ := conditional_shift hx μ hμ P hP (tree_probability_pos hx μ P hP he)
  let g := fun e => conditionalEdge μ P e - edgeMean μ e
  have eq (U : Finset (Fin n)) :
      touchingGain μ P U = ∑ e ∈ internalEdges P,
        if e ∉ internalEdges (P \ U) then g e else 0 := by
    rw [← sum_filter]
    have hfil : (internalEdges P).filter (fun e => e ∉ internalEdges (P \ U)) =
        internalEdges P \ internalEdges (P \ U) := by ext e; simp
    rw [hfil]; rfl
  simp_rw [eq]
  rw [sum_comm]
  have hsum : excess x P = ∑ e ∈ internalEdges P, 2 * g e := by
    rw [← mul_sum]
    unfold g
    linarith only [htot]
  rw [hsum]
  apply sum_le_sum
  intro e he
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr (hi e he))
  exact_mod_cast two_ends P C hd e he
end Reservations.Exterior.Trees

namespace Reservations.Exterior.Trees
open TSPGap Finset
variable {n : ℕ} {x : Edge (n+1) → ℝ}

/-- The marginal expression for the expected number of repairs equals
the conditional mean of the sample-by-sample integral deficiency.
This applies on every positive conditioning event. -/
theorem repairs_as_expectation (μ : TreeDist n (internal x)) (P U : Finset (Fin n))
    (hp : 0 < μ.probEvent (InducesTreeOn P)) (ho : (P \ U).Nonempty) :
    repairs μ P U =
      (∑ T ∈ univ.filter (fun T => (internalEdges P ∩ T).card + 1 = P.card),
        μ.prob T * (((P \ U).card - 1 - (internalEdges (P \ U) ∩ T).card : ℕ) : ℝ)) /
        μ.probEvent (InducesTreeOn P) := by
  classical
  unfold repairs conditionalEdge
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, eq_div_iff hp.ne', sub_mul, div_mul_cancel₀ _ hp.ne']
  simp_rw [probEvent_filter, sum_filter]
  rw [sum_comm (s := internalEdges (P \ U)), mul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro T _
  by_cases ht : μ.prob T = 0
  · simp [ht]
  have htree := μ.support_spanningTree T ht
  by_cases hev : InducesTreeOn P T
  · have hcard := (inducesTreeOn_iff_card htree P).mp hev
    simp only [hev, hcard, and_true, ite_true]
    rw [← sum_filter, sum_const, nsmul_eq_mul, filter_mem_eq_inter,
      Nat.cast_sub (show (internalEdges (P \ U) ∩ T).card ≤ (P \ U).card - 1 by
        have := card_internal_inter_add_one_le htree ho; omega)]
    ring
  · have hcard := (inducesTreeOn_iff_card htree P).not.mp hev
    simp [hev,hcard]
end Reservations.Exterior.Trees
