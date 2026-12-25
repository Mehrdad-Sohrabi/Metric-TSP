import Reservations.DetDraws

/-!
# The draw labels have a real stable generating polynomial

For the three-exit layer we condition the law of the draw labels on the number of designated
labels. TSPGap's coefficient extraction (`isRealStableOrZero_projectCount`) and Bernoulli rank law
(`exists_bernoulli_rank_law`) need a real stable, fixed-rank weight on label sets.

* `pushW`: the weight `S ↦ P(Y = S)` of a law of random label sets; `genPoly_pushW`,
  `weightMass_pushW`, `totalMass_pushW`, `weightNonneg_pushW`, `fixedRank_pushW`;
* `isRealStable_single`: a single random choice has the stable linear form `∑ π_l X_l`;
* `genPoly_triple`: for an independent triple (set, choice, choice) on the disjoint union, the
  generating polynomial is the product of the three renamed factors;
* `onRegion_face`: the conditioned tree law is TSPGap's `faceDist` for the outer cost, so its
  generating polynomial is real stable (`isRealStable_genPoly_faceDist`);
* `draws_stable`, `draws_rank`: the draw labels of `Conditioned.draws` have a real stable
  generating polynomial of fixed rank `(n−1)+2`.
-/

noncomputable section
namespace Reservations.Exterior.Spectral
open Finset TSPGap
open Reservations.Exterior.Trees Reservations.Exterior.Trees.Count
open scoped Classical

section
variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq ι]

/-- The weight `S ↦ P(Y = S)` of a law of random label sets. -/
def pushW (q : Law Ω) (Y : Ω → Finset ι) : Finset ι → ℝ :=
  fun S => ∑ w, if Y w = S then q.mass w else 0

theorem pushW_sum (q : Law Ω) (Y : Ω → Finset ι) (g : Finset ι → ℝ) :
    ∑ S, pushW q Y S * g S = ∑ w, q.mass w * g (Y w) := by
  unfold pushW
  simp_rw [sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  exact sum_congr rfl fun w _ => by rw [sum_ite_eq]; simp

theorem genPoly_pushW (q : Law Ω) (Y : Ω → Finset ι) :
    genPoly (pushW q Y) =
      ∑ w, MvPolynomial.C (q.mass w) * ∏ i ∈ Y w, (MvPolynomial.X i : MvPolynomial ι ℝ) := by
  unfold genPoly pushW
  simp_rw [map_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  simp_rw [apply_ite MvPolynomial.C, map_zero, ite_mul, zero_mul]
  rw [sum_ite_eq]
  simp

theorem weightMass_pushW (q : Law Ω) (Y : Ω → Finset ι) (A : Finset ι → Prop) :
    weightMass (pushW q Y) A = q.avg (fun w => if A (Y w) then 1 else 0) := by
  have h := pushW_sum q Y (fun S => if A S then 1 else 0)
  unfold weightMass Law.avg
  rw [← h]
  exact sum_congr rfl fun S _ => by split <;> simp

theorem totalMass_pushW (q : Law Ω) (Y : Ω → Finset ι) : totalMass (pushW q Y) = 1 := by
  have h := weightMass_pushW q Y (fun _ => True)
  simp only [if_true, q.avg_const] at h
  rw [← h]
  unfold weightMass totalMass
  simp

theorem weightNonneg_pushW (q : Law Ω) (Y : Ω → Finset ι) : WeightNonneg (pushW q Y) :=
  fun S => sum_nonneg fun w _ => by split <;> [exact q.nonneg w; exact le_rfl]

theorem fixedRank_pushW (q : Law Ω) (Y : Ω → Finset ι) {r : ℕ}
    (h : ∀ w, q.mass w ≠ 0 → (Y w).card = r) : FixedRankWeight r (pushW q Y) := by
  intro S hS
  obtain ⟨w, -, hw⟩ := exists_ne_zero_of_sum_ne_zero hS
  by_cases hY : Y w = S
  · rw [if_pos hY] at hw
    rw [← hY]
    exact h w hw
  · rw [if_neg hY] at hw
    exact absurd rfl hw

end

/-- **A single random choice has a real stable generating polynomial.** -/
theorem isRealStable_single {L : Type} [Fintype L] [DecidableEq L] (q : Law L) :
    IsRealStable (genPoly (pushW q (fun l => {l}))) := by
  rw [genPoly_pushW]
  simp only [prod_singleton]
  intro z hz
  simp only [map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X, MvPolynomial.eval_C,
    MvPolynomial.eval_X]
  intro h0
  obtain ⟨l0, hl0⟩ := q.positive_outcome
  have him := congrArg Complex.im h0
  rw [Complex.im_sum] at him
  simp only [Complex.coe_algebraMap, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, Complex.zero_im] at him
  have hpos : 0 < ∑ l, q.mass l * (z l).im :=
    lt_of_lt_of_le (mul_pos hl0 (hz l0))
      (single_le_sum (f := fun l => q.mass l * (z l).im)
        (fun l _ => mul_nonneg (q.nonneg l) (hz l).le) (mem_univ l0))
  linarith

section
variable {Ω E L : Type} [Fintype Ω] [Fintype E] [Fintype L] [DecidableEq E] [DecidableEq L]

/-- The generating polynomial of an independent (set, choice, choice) triple factors. -/
theorem genPoly_triple (q1 : Law Ω) (Y1 : Ω → Finset E) (q2 q3 : Law L) :
    genPoly (pushW (joint (joint q1 q2) q3)
      (fun z => ((Y1 z.1.1).disjSum {z.1.2}).disjSum {z.2})) =
      MvPolynomial.rename (Sum.inl ∘ Sum.inl) (genPoly (pushW q1 Y1)) *
      MvPolynomial.rename (Sum.inl ∘ Sum.inr) (genPoly (pushW q2 (fun l => {l}))) *
      MvPolynomial.rename Sum.inr (genPoly (pushW q3 (fun l => {l}))) := by
  simp only [genPoly_pushW, map_sum, map_mul, MvPolynomial.rename_C, map_prod,
    MvPolynomial.rename_X, prod_singleton, Function.comp]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [sum_mul, mul_sum]
  have h3 : ∀ F : Ω → L → L → MvPolynomial ((E ⊕ L) ⊕ L) ℝ,
      ∑ a, ∑ b, ∑ c, F a b c = ∑ c, ∑ b, ∑ a, F a b c := by
    intro F
    calc ∑ a, ∑ b, ∑ c, F a b c = ∑ a, ∑ c, ∑ b, F a b c := sum_congr rfl fun a _ => sum_comm
      _ = ∑ c, ∑ a, ∑ b, F a b c := sum_comm
      _ = ∑ c, ∑ b, ∑ a, F a b c := sum_congr rfl fun c _ => sum_comm
  refine (h3 _).trans ?_
  refine sum_congr rfl fun c _ => sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  simp only [joint, prod_disjSum, prod_singleton, map_mul]
  ring

end

/-! ### The conditioned tree law is a face distribution -/

section
variable {n : ℕ} {y : Vec n}

theorem onRegion_face (μ : TreeDist n y) (P : Finset (Fin n)) (hP : P.Nonempty)
    (hp : 0 < μ.probEvent (InducesTreeOn P)) :
    pushW (onRegion μ P hp) (fun T => T.val) =
      faceDist μ.prob (Conditioned.outerCost P) ((n-1) - (P.card-1)) := by
  set r := (n-1) - (P.card-1) with hr
  have he (T) : faceWeight μ.prob (Conditioned.outerCost P) r T =
      if InducesTreeOn P T then μ.prob T else 0 := by
    by_cases ht : μ.prob T = 0
    · simp [faceWeight, ht]
    have hs := μ.support_spanningTree T ht
    have hh : setCost (Conditioned.outerCost P) T = r ↔ InducesTreeOn P T := by
      rw [tree_event_card hP hs]
      have h1 := Conditioned.rank_split P hs
      have h2 : P.card ≤ n := by simpa only [card_univ, Fintype.card_fin] using card_le_univ P
      rw [hr]
      omega
    simp only [faceWeight, hh]
  have htot : totalMass (faceWeight μ.prob (Conditioned.outerCost P) r) =
      μ.probEvent (InducesTreeOn P) := by
    rw [totalMass, probEvent_filter, sum_filter]
    exact sum_congr rfl fun T _ => he T
  funext S
  unfold pushW faceDist
  rw [htot, he S]
  by_cases hS : S ∈ treeFamily n
  · rw [Fintype.sum_eq_single ⟨S, hS⟩]
    · simp only [if_pos rfl, onRegion, asLaw]
      split_ifs <;> simp [mul_div_assoc]
    · intro T hT
      have : T.val ≠ S := fun h => hT (Subtype.ext h)
      simp [this]
  · have h1 : ∀ T : Sample n, T.val ≠ S := fun T h => hS (h ▸ T.2)
    have h2 : ¬ InducesTreeOn P S := fun h => hS (mem_treeFamily.mpr h.1)
    simp [h1, h2]

theorem onRegion_stable (μ : TreeDist n y) (hμ : IsMaxEntropyLimit μ) (P : Finset (Fin n))
    (hP : P.Nonempty) (hp : 0 < μ.probEvent (InducesTreeOn P)) :
    IsRealStable (genPoly (pushW (onRegion μ P hp) (fun T => T.val))) := by
  set r := (n-1) - (P.card-1) with hr
  have hmin (T) (ht : μ.prob T ≠ 0) : r ≤ setCost (Conditioned.outerCost P) T := by
    have h1 := Conditioned.rank_split P (μ.support_spanningTree T ht)
    have h2 := card_internal_inter_add_one_le (μ.support_spanningTree T ht) hP
    rw [hr]
    omega
  have hmass : 0 < totalMass (faceWeight μ.prob (Conditioned.outerCost P) r) := by
    have hface : ∀ T, faceWeight μ.prob (Conditioned.outerCost P) r T =
        if InducesTreeOn P T then μ.prob T else 0 := by
      intro T
      by_cases ht : μ.prob T = 0
      · simp [faceWeight, ht]
      have hs := μ.support_spanningTree T ht
      have hh : setCost (Conditioned.outerCost P) T = r ↔ InducesTreeOn P T := by
        rw [tree_event_card hP hs]
        have h1 := Conditioned.rank_split P hs
        have h2 : P.card ≤ n := by simpa only [card_univ, Fintype.card_fin] using card_le_univ P
        rw [hr]
        omega
      simp only [faceWeight, hh]
    rw [totalMass]
    simp_rw [hface]
    rw [← sum_filter, ← probEvent_filter]
    exact hp
  rw [onRegion_face μ P hP hp]
  exact isRealStable_genPoly_faceDist hμ.treeRealStable μ.fixedRankWeight μ.weightNonneg hmin
    hmass

end

/-! ### The draw labels -/

section
variable {n : ℕ} {x : Vec (n+1)}

/-- **The draw labels have a real stable generating polynomial.** -/
theorem draws_stable (P : Finset (Fin n)) (hx : x ∈ subtourLP (n+1))
    (ν : TreeDist n (internal x)) (hν : IsMaxEntropyLimit ν) (hP : P.Nonempty)
    (hp : 0 < ν.probEvent (InducesTreeOn P)) :
    IsRealStable (genPoly (pushW (Conditioned.draws P hx ν hp) drawSet)) := by
  have h := genPoly_triple (onRegion ν P hp) (fun T => T.val) (rootLaw hx) (rootLaw hx)
  have hd : pushW (Conditioned.draws P hx ν hp) drawSet =
      pushW (joint (joint (onRegion ν P hp) (rootLaw hx)) (rootLaw hx))
        (fun z => ((z.1.1.val).disjSum {z.1.2}).disjSum {z.2}) := rfl
  rw [hd, h]
  exact (((onRegion_stable ν hν P hP hp).rename _).mul ((isRealStable_single _).rename _)).mul
    ((isRealStable_single _).rename _)

/-- **Fixed rank**: every draw has `n − 1` tree edges and two root labels. -/
theorem draws_rank (P : Finset (Fin n)) (hx : x ∈ subtourLP (n+1))
    (ν : TreeDist n (internal x)) (hp : 0 < ν.probEvent (InducesTreeOn P)) :
    FixedRankWeight ((n - 1) + 2) (pushW (Conditioned.draws P hx ν hp) drawSet) := by
  refine fixedRank_pushW _ _ fun z _ => ?_
  unfold drawSet
  rw [card_disjSum, card_disjSum, card_singleton, card_singleton,
    (mem_treeFamily.mp z.1.1.2).2.1]

end

end Reservations.Exterior.Spectral
