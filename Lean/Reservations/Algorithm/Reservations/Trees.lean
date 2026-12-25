import Reservations.Exterior
import TSPGap.MaxEntropyExistence
import TSPGap.Rayleigh

/-! ### Specialization to spanning trees

Use the proved Rayleigh inequality and the spanning-tree polytope theorem
from TSPGap. We include all labels in the adjustment loop. Zero target
marginals can be approximated this way as well.
-/

namespace Reservations.Exterior.Trees
open TSPGap Finset

variable {n : ℕ}

abbrev Edge (n : ℕ) := Sym2 (Fin n)
abbrev Sample (n : ℕ) := ↥(treeFamily n)

noncomputable def flag (n : ℕ) (e : Edge n) (T : Sample n) : ℕ :=
  if e ∈ T.val then 1 else 0

theorem flag_binary (e : Edge n) (T : Sample n) : flag n e T ≤ 1 := by
  unfold flag
  split <;> omega

theorem flag_total (T : Sample n) : ∑ e, flag n e T = n - 1 := by
  unfold flag
  rw [← sum_filter]
  simpa using (mem_treeFamily.mp T.property).2.1

theorem sample_bound (n : ℕ) : Fintype.card (Sample n) ≤ 2 ^ Fintype.card (Edge n) := by
  rw [← Fintype.card_finset]
  exact Fintype.card_subtype_le _

theorem sample_nonempty (hn : 2 ≤ n) : Nonempty (Sample n) := by
  obtain ⟨T,hT⟩ := treeFamily_nonempty hn
  exact ⟨⟨T,hT⟩⟩

noncomputable def asLaw {y : Edge n → ℝ} (μ : TreeDist n y) : Law (Sample n) where
  mass T := μ.prob T.val
  nonneg T := μ.prob_nonneg T.val
  normalized := by
    rw [sum_coe_sort (treeFamily n) μ.prob]
    exact (isMarginalOf_of_treeDist μ).total

theorem asLaw_event {y : Edge n → ℝ} (μ : TreeDist n y)
    (P : Finset (Edge n) → Prop) [DecidablePred P] :
    (asLaw μ).avg (fun T => if P T.val then 1 else 0) = μ.probEvent P := by
  classical
  unfold Law.avg
  simp only [asLaw, mul_ite, mul_one, mul_zero]
  rw [sum_coe_sort (treeFamily n) (fun T => if P T then μ.prob T else 0),
    probEvent_filter, sum_filter]
  refine sum_subset (subset_univ _) (fun T _ hT => ?_)
  have hz : μ.prob T = 0 :=
    by_contra (fun h => hT (mem_treeFamily.mpr (μ.support_spanningTree T h)))
  simp [hz]

theorem asLaw_marginal {y : Edge n → ℝ} (μ : TreeDist n y)
    (e : Edge n) (he : e ∈ edgeFinset n) :
    (asLaw μ).avg (Law.feature (flag n) e) = y e := by
  have heq : Law.feature (flag n) e =
      (fun T : Sample n => if e ∈ T.val then (1:ℝ) else 0) := by
    funext T; by_cases h : e ∈ T.val <;> simp [Law.feature, flag, h]
  rw [heq, asLaw_event μ (fun T => e ∈ T), probEvent_filter, μ.marginals e he]

theorem flag_score (u : Edge n → ℝ) (T : Sample n) :
    Law.logScore (flag n) u T = ∑ e ∈ T.val, u e := by
  unfold Law.logScore flag
  simp only [apply_ite Nat.cast, Nat.cast_one, Nat.cast_zero, mul_ite, mul_one, mul_zero]
  rw [← sum_filter]
  simp

theorem gibbs_eq [Nonempty (Sample n)] (hn : 2 ≤ n) (u : Edge n → ℝ) :
    Law.productLaw (flag n) u = asLaw (gibbsTreeDist hn u) := by
  have hz : Law.partition (Law.logScore (flag n) u) = ExpFamily.partition (treeFamily n) u := by
    unfold Law.partition ExpFamily.partition
    rw [← sum_coe_sort (treeFamily n) (ExpFamily.expWeight u)]
    exact sum_congr rfl fun T _ => by rw [flag_score]; rfl
  suffices he : (Law.productLaw (flag n) u).mass = (asLaw (gibbsTreeDist hn u)).mass by
    exact Law.mk.injEq _ _ _ _ _ _ |>.mpr he
  funext T
  change Real.exp (Law.logScore (flag n) u T) / Law.partition (Law.logScore (flag n) u)
    = ExpFamily.gibbs (treeFamily n) u T.val
  rw [hz, flag_score, ExpFamily.gibbs_of_mem u T.property]
  rfl

theorem edge_anticorrelation [Nonempty (Sample n)] (hn : 2 ≤ n) :
    Law.AntiCorrelated (flag n) := by
  intro u i j hij
  let μ := gibbsTreeDist hn u
  have hμ : IsMaxEntropyLimit μ := by
    intro δ hδ
    exact ⟨_, μ, gibbsTreeDist_isLambdaUniform hn u, fun T => by simp [hδ.le]⟩
  have hnc := hμ.negCorrelation hij
  rw [← asLaw_event μ (fun T => i ∈ T ∧ j ∈ T), ← asLaw_event μ (fun T => i ∈ T),
      ← asLaw_event μ (fun T => j ∈ T)] at hnc
  have hflag (e : Edge n) :
      (fun T : Sample n => (flag n e T : ℝ)) =
      (fun T : Sample n => if e ∈ T.val then (1:ℝ) else 0) := by
    funext T; by_cases h : e ∈ T.val <;> simp [flag, h]
  rw [gibbs_eq hn, hflag i, hflag j, Law.cov, sub_nonpos]
  have hid : (fun T : Sample n =>
      (if i ∈ T.val then (1:ℝ) else 0) * (if j ∈ T.val then (1:ℝ) else 0)) =
      (fun T : Sample n => if i ∈ T.val ∧ j ∈ T.val then (1:ℝ) else 0) := by
    funext T
    by_cases hi : i ∈ T.val <;> by_cases hj : j ∈ T.val <;> simp [hi,hj]
  rw [hid]
  exact hnc

/-- Accuracy for the internal-tree law on n vertices, with n+1 denoting
the size of the instance before the root was taken out. The update budget
uses all Sym2 labels, including diagonal labels of identically zero count. -/
theorem tree_accuracy (hn : 2 ≤ n) (x : Edge n → ℝ) (hx : InTreePolytope n x)
    (b : ℕ)
    (hb : 4 * (Fintype.card (Edge n) : ℝ) *
      (10^14 * ((n:ℝ)+1) * (Fintype.card (Edge n) : ℝ)^2)^2 < b) :
    letI := sample_nonempty hn
    let α := 1 / (10^14 * ((n:ℝ)+1) * (Fintype.card (Edge n) : ℝ)^2)
    ∃ q : Law (Sample n), (∀ e ∈ edgeFinset n, q.avg (Law.feature (flag n) e) = x e) ∧
      ∃ l : List (Edge n), l.length < b ∧
        (∀ w, ∃ k : ℕ, k < b ∧ Real.exp (Law.score (Law.feature (flag n)) α l w) =
          ((1+α)⁻¹)^k) ∧
        (Law.gibbs (Law.score (Law.feature (flag n)) α l)).tv q ≤
          1/(10^14*((n:ℝ)+1)) ∧
        ∀ f : Sample n → ℝ, (∀ w, -((n:ℝ)+1+1) ≤ f w ∧ f w ≤ ((n:ℝ)+1)/2) →
          ∃ w, 0 < (Law.gibbs (Law.score (Law.feature (flag n)) α l)).mass w ∧
            f w < q.avg f + 1/10^13 := by
  let _ := sample_nonempty hn
  let _ : Nonempty (Edge n) := ⟨s((⟨0,by omega⟩ : Fin n), (⟨1,by omega⟩ : Fin n))⟩
  obtain ⟨μ⟩ := exists_treeDist_of_inTreePolytope hn hx
  have hsz : (3:ℝ) ≤ (n:ℝ)+1 := by exact_mod_cast (by omega : 3 ≤ n+1)
  obtain ⟨q,hq,l,_,hlen,hpow,htv,hsel⟩ :=
    (asLaw μ).exterior_accuracy (flag n) flag_binary (n-1) flag_total
      (sample_bound n) (edge_anticorrelation hn) ((n:ℝ)+1) hsz b hb
  refine ⟨q,?_,l,hlen,hpow,htv,hsel⟩
  exact fun e he => (hq e).trans (asLaw_marginal μ e he)

/-- Regard the last city as the root and discard incident edges. -/
def internal (x : Edge (n+1) → ℝ) (e : Edge n) := x (Sym2.map Fin.castSucc e)

theorem inside_map (S : Finset (Fin n)) :
    insideEdges (S.image Fin.castSucc) = (insideEdges S).image (Sym2.map Fin.castSucc) := by
  rw [insideEdges_eq_sym2, insideEdges_eq_sym2, sym2_image, filter_image]
  simp only [Sym2.isDiag_map (Fin.castSucc_injective n)]

theorem inside_sum (x : Edge (n+1) → ℝ) (S : Finset (Fin n)) :
    ∑ e ∈ insideEdges S, internal x e = ∑ e ∈ insideEdges (S.image Fin.castSucc), x e := by
  rw [inside_map, sum_image (Sym2.map.injective (Fin.castSucc_injective n)).injOn]
  rfl

theorem last_not_mem (S : Finset (Fin n)) : Fin.last n ∉ S.image Fin.castSucc := by
  intro h
  obtain ⟨i,_,hi⟩ := mem_image.mp h
  exact Fin.castSucc_ne_last i hi

theorem last_compl (n : ℕ) : (univ : Finset (Fin n)).image Fin.castSucc = {Fin.last n}ᶜ := by
  apply Finset.ext
  intro i
  induction i using Fin.lastCases with
  | last => simp
  | cast i => simp [Fin.castSucc_ne_last]

theorem internal_polytope {x : Edge (n+1) → ℝ} (hx : x ∈ subtourLP (n+1)) :
    InTreePolytope n (internal x) where
  nonneg _ _ := hx.1 _
  total := by
    rw [← insideEdges_univ, inside_sum x, sum_insideEdges_eq hx,
      card_image_of_injective _ (Fin.castSucc_injective n), card_univ, Fintype.card_fin,
      last_compl, cutSum_compl, hx.2.1]
    norm_num
  inside_le S hS := by
    have hne : S.image Fin.castSucc ≠ univ := by
      intro h
      exact last_not_mem S (h.symm ▸ mem_univ (Fin.last n))
    have hc := hx.2.2 _ (hS.image Fin.castSucc) hne
    rw [inside_sum x, sum_insideEdges_eq hx,
        card_image_of_injective _ (Fin.castSucc_injective n)]
    linarith only [hc]

abbrev RootLabel (n : ℕ) := ↥(cutEdges {Fin.last n})

/-- One draw of a label incident to the last city. -/
noncomputable def rootLaw {x : Edge (n+1) → ℝ} (hx : x ∈ subtourLP (n+1)) :
    Law (RootLabel n) where
  mass e := x e.val / 2
  nonneg e := div_nonneg (hx.1 e.val) (by norm_num)
  normalized := by
    rw [sum_coe_sort _ (fun e => x e / 2)]
    simp only [div_eq_mul_inv, ← sum_mul]
    change cutSum x {Fin.last n} * 2⁻¹ = 1
    rw [hx.2.1]
    norm_num

noncomputable def splitMean {x : Edge (n+1) → ℝ} (hx : x ∈ subtourLP (n+1))
    (q : Law (Sample n)) (f : Sample n → RootLabel n → RootLabel n → ℝ) :=
  q.avg (fun T => (rootLaw hx).avg fun a => (rootLaw hx).avg (f T a))

noncomputable def sampleCost (c : Edge (n+1) → ℝ)
    (T : Sample n) (a b : RootLabel n) : ℝ :=
  (∑ e ∈ T.val, internal c e) + c a.val + c b.val

theorem root_mean {x : Edge (n+1) → ℝ} (hx : x ∈ subtourLP (n+1))
    (c : Edge (n+1) → ℝ) :
    (rootLaw hx).avg (fun e => c e.val) = cutSum (fun e => c e * x e) {Fin.last n} / 2 := by
  unfold Law.avg
  change (∑ e : RootLabel n, x e.val / 2 * c e.val) = _
  rw [sum_coe_sort _ (fun e => x e / 2 * c e)]
  unfold cutSum
  simp only [div_eq_mul_inv, sum_mul]
  exact sum_congr rfl fun _ _ => by ring

theorem split_sum (f : Edge (n+1) → ℝ) :
    ∑ e ∈ edgeFinset n, internal f e + cutSum f {Fin.last n} =
      ∑ e ∈ edgeFinset (n+1), f e := by
  have hs := sum_add_sum_compl {Fin.last n} (fun i => cutSum f {i})
  rw [sum_singleton, sum_cutSum_singleton_inside f, sum_cutSum_singleton_inside f univ,
      cutSum_compl, insideEdges_univ, cutSum_univ'] at hs
  rw [← insideEdges_univ, inside_sum, last_compl]
  linarith only [hs]

theorem tree_mean (c x : Edge n → ℝ) (q : Law (Sample n))
    (hq : ∀ e ∈ edgeFinset n, q.avg (Law.feature (flag n) e) = x e) :
    q.avg (fun T => ∑ e ∈ T.val, c e) = lpCost c x := by
  have he (T : Sample n) : ∑ e ∈ T.val, c e =
      ∑ e ∈ edgeFinset n, c e * Law.feature (flag n) e T := by
    have hsub : T.val ⊆ edgeFinset n := by
      intro e he
      exact mem_filter.mpr ⟨mem_univ _,(mem_treeFamily.mp T.property).1 e he⟩
    have hfil : (edgeFinset n).filter (fun e => e ∈ T.val) = T.val := by
      ext e
      exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨hsub h,h⟩⟩
    simp only [Law.feature, flag, apply_ite Nat.cast, Nat.cast_zero, Nat.cast_one,
      mul_ite, mul_one, mul_zero]
    rw [← sum_filter, hfil]
  rw [funext he, q.avg_sum (edgeFinset n) (fun e T => c e * Law.feature (flag n) e T)]
  apply sum_congr rfl
  intro e he
  rw [q.avg_smul (c e) (Law.feature (flag n) e), hq e he]

/-- The two independent leaf draws preserve the LP objective exactly. -/
theorem split_mean_cost {x : Edge (n+1) → ℝ} (hx : x ∈ subtourLP (n+1))
    (c : Edge (n+1) → ℝ) (q : Law (Sample n))
    (hq : ∀ e ∈ edgeFinset n, q.avg (Law.feature (flag n) e) = internal x e) :
    splitMean hx q (sampleCost c) = lpCost c x := by
  let cost := fun T : Sample n => ∑ e ∈ T.val, internal c e
  let draw := fun e : RootLabel n => c e.val
  let D := (rootLaw hx).avg draw
  have he (T : Sample n) : (rootLaw hx).avg (fun a =>
       (rootLaw hx).avg (sampleCost c T a)) = cost T + D + D := by
    have hi (a : RootLabel n) : (rootLaw hx).avg (sampleCost c T a) = cost T + draw a + D := by
      unfold sampleCost
      rw [Law.avg_add _ (fun _ => cost T + draw a) draw, Law.avg_const]
    rw [funext hi, Law.avg_add _ (fun a => cost T + draw a) (fun _ => D),
        Law.avg_add _ (fun _ => cost T) draw, Law.avg_const, Law.avg_const]
  unfold splitMean
  rw [funext he, q.avg_add (fun T => cost T + D) (fun _ => D),
      q.avg_add cost (fun _ => D), q.avg_const]
  unfold D draw cost
  rw [root_mean, tree_mean _ _ q hq]
  have hs := split_sum (fun e => c e * x e)
  unfold lpCost internal at *
  linarith only [hs]

/-- Subtour LP specialization. We sample the internal tree and independently
draw two labels at the last city, retaining their order. For every bounded
objective on this sample space, there are positive-mass choices under the
adjusted law whose score is within the stated error of the ideal mean.
This result leaves the actual evaluation of conditional means and the
graph-specific bound on the objective to the exterior construction. -/
theorem subtour_accuracy (hn : 2 ≤ n) (x : Edge (n+1) → ℝ) (hx : x ∈ subtourLP (n+1))
    (b : ℕ)
    (hb : 4 * (Fintype.card (Edge n) : ℝ) *
      (10^14 * ((n:ℝ)+1) * (Fintype.card (Edge n) : ℝ)^2)^2 < b) :
    letI := sample_nonempty hn
    let α := 1 / (10^14 * ((n:ℝ)+1) * (Fintype.card (Edge n) : ℝ)^2)
    ∃ q : Law (Sample n),
      (∀ e ∈ edgeFinset n, q.avg (Law.feature (flag n) e) = internal x e) ∧
      (∀ c : Edge (n+1) → ℝ, splitMean hx q (sampleCost c) = lpCost c x) ∧
      ∃ l : List (Edge n), l.length < b ∧
        (∀ w, ∃ k : ℕ, k < b ∧ Real.exp (Law.score (Law.feature (flag n)) α l w) =
          ((1+α)⁻¹)^k) ∧
        (Law.gibbs (Law.score (Law.feature (flag n)) α l)).tv q ≤
          1/(10^14*((n:ℝ)+1)) ∧
        ∀ f : Sample n → RootLabel n → RootLabel n → ℝ,
          (∀ T a d, -((n:ℝ)+1+1) ≤ f T a d ∧ f T a d ≤ ((n:ℝ)+1)/2) →
          ∃ T a d, 0 < (Law.gibbs (Law.score (Law.feature (flag n)) α l)).mass T ∧
            0 < (rootLaw hx).mass a ∧ 0 < (rootLaw hx).mass d ∧
            f T a d < splitMean hx q f + 1/10^13 := by
  let _ := sample_nonempty hn
  obtain ⟨q,hq,l,hlen,hpow,htv,hsel⟩ :=
    tree_accuracy hn (internal x) (internal_polytope hx) b hb
  refine ⟨q,hq,fun c => split_mean_cost hx c q hq,l,hlen,hpow,htv,?_⟩
  intro f hf
  let r := rootLaw hx
  let F := fun T a => r.avg (f T a)
  let G := fun T => r.avg (F T)
  have hbnd (g : RootLabel n → ℝ)
      (hg : ∀ a, -((n:ℝ)+1+1) ≤ g a ∧ g a ≤ ((n:ℝ)+1)/2) :
      -((n:ℝ)+1+1) ≤ r.avg g ∧ r.avg g ≤ ((n:ℝ)+1)/2 := by
    constructor
    · rw [← r.avg_const (-((n:ℝ)+1+1))]
      exact r.avg_mono fun i => (hg i).1
    · rw [← r.avg_const (((n:ℝ)+1)/2)]
      exact r.avg_mono fun i => (hg i).2
  obtain ⟨T,hT,hg⟩ := hsel G (fun T =>
    hbnd (F T) (fun a => hbnd (f T a) (hf T a)))
  obtain ⟨a,ha,hfa⟩ := r.exists_below (F T)
  obtain ⟨d,hd,hfd⟩ := r.exists_below (f T a)
  exact ⟨T,a,d,hT,ha,hd,hfd.trans_lt (hfa.trans_lt hg)⟩

end Reservations.Exterior.Trees
