import Reservations.FourWiring
import TSPGap.RayleighCondition

/-!
# `ν'_j ≤ ν_j` on the four-exit layer of `draws` (the (P2) half of `Stage.PairLaws`)

Draft lines 1212–1233: "Prescribing present labels and removing them preserves this assertion
... without increasing any remaining marginal ... This proves nonpositive covariance after each
conditioning."

* `neg3`: for a Rayleigh weight, `P(e, f, g) · Z ≤ P(e, f) · P(g)` (conditioning on `e`, then
  pairwise negative correlation twice; TSPGap `negCorrelation_contract`,
  `negCorrelation_of_rayleighNonneg`), cross-multiplied, zero masses allowed;
* `layer_sum`: averages over the layer `|Y ∩ Sx| = s` of a fixed-rank label law are sums against
  the projected weight `projectCount (pushW q Y) (univ ∖ Sx) (r − s)`;
* `pairP2_draws`: (P2) `pairM · P(N = 4) ≤ pairZ · ν_j` for `draws`, every ordered pair `e ≠ f`
  of designated exits and every `C ⊆ Sx` (the layer weight is stable or zero:
  `isRealStableOrZero_projectCount`, `draws_stable`, `draws_rank`).
-/

noncomputable section
namespace Reservations.Exterior.Spectral
open Finset TSPGap
open Reservations.Exterior.Trees Reservations.Exterior.Trees.Count
open scoped Classical

section weights
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Three-way negative correlation** for a nonnegative Rayleigh weight. -/
theorem neg3 {w : Finset ι → ℝ} (hR : RayleighNonneg (genPoly w)) (hnn : WeightNonneg w)
    {e f g : ι} (hef : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g) :
    (∑ S ∈ univ.filter (fun S => e ∈ S ∧ (f ∈ S ∧ g ∈ S)), w S) * (∑ S, w S) ≤
      (∑ S ∈ univ.filter (fun S => e ∈ S ∧ f ∈ S), w S) *
        (∑ S ∈ univ.filter (fun S => g ∈ S), w S) := by
  have h1 := negCorrelation_contract hR hfg (Ne.symm hef) (Ne.symm heg)
  have h2 := negCorrelation_of_rayleighNonneg hR heg
  set A := ∑ S ∈ univ.filter (fun S => e ∈ S), w S
  set T := ∑ S ∈ univ.filter (fun S => e ∈ S ∧ (f ∈ S ∧ g ∈ S)), w S
  set B := ∑ S ∈ univ.filter (fun S => e ∈ S ∧ f ∈ S), w S
  set Cg := ∑ S ∈ univ.filter (fun S => e ∈ S ∧ g ∈ S), w S
  set G := ∑ S ∈ univ.filter (fun S => g ∈ S), w S
  set Z := ∑ S, w S
  have hT0 : 0 ≤ T := sum_nonneg fun S _ => hnn S
  have hB0 : 0 ≤ B := sum_nonneg fun S _ => hnn S
  have hG0 : 0 ≤ G := sum_nonneg fun S _ => hnn S
  have hZ0 : 0 ≤ Z := sum_nonneg fun S _ => hnn S
  have hTA : T ≤ A := sum_le_sum_of_subset_of_nonneg
    (fun S hS => by simp only [mem_filter] at hS ⊢; exact ⟨hS.1, hS.2.1⟩) fun S _ _ => hnn S
  rcases (hT0.trans hTA).eq_or_lt with hA | hA
  · have : T = 0 := le_antisymm (hTA.trans hA.symm.le) hT0
    rw [this, zero_mul]
    exact mul_nonneg hB0 hG0
  · -- `A T Z ≤ B Cg Z ≤ B A G`
    have h3 : A * (T * Z) ≤ A * (B * G) := by
      nlinarith [mul_le_mul_of_nonneg_right h1 hZ0, mul_le_mul_of_nonneg_left h2 hB0]
    exact le_of_mul_le_mul_left h3 hA

theorem rayleigh_of_orZero {w : Finset ι → ℝ} (h : IsRealStableOrZero (genPoly w)) :
    RayleighNonneg (genPoly w) := by
  rcases h with h0 | hst
  · rw [h0]
    intro i j x
    simp [rayleighDiff]
  · exact rayleighNonneg_genPoly hst

end weights

section layer
variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq ι]

/-- **Layer averages as sums against the projected weight.** -/
theorem layer_sum (q : Law Ω) (Y : Ω → Finset ι) {r : ℕ} (hrank : ∀ w, (Y w).card = r)
    (Sx : Finset ι) {s : ℕ} (hs : s ≤ r) (G : Finset ι → ℝ) :
    ∑ U, projectCount (pushW q Y) (univ \ Sx) (r - s) U * G U =
      q.avg (fun w => if (Y w ∩ Sx).card = s then G (Y w ∩ Sx) else 0) := by
  rw [sum_projectCount_mul]
  have e : ∀ S : Finset ι, (if (S ∩ (univ \ Sx)).card = r - s then
      pushW q Y S * G (S \ (univ \ Sx)) else 0) =
      pushW q Y S * (if (S ∩ (univ \ Sx)).card = r - s then G (S \ (univ \ Sx)) else 0) := by
    intro S; split_ifs <;> ring
  rw [sum_congr rfl fun S _ => e S, pushW_sum]
  unfold Law.avg
  refine sum_congr rfl fun w _ => ?_
  congr 1
  have hsplit : (Y w ∩ Sx).card + (Y w ∩ (univ \ Sx)).card = r := by
    rw [← hrank w, ← card_union_of_disjoint]
    · congr 1
      ext a; by_cases ha : a ∈ Sx <;> simp [ha]
    · rw [disjoint_left]
      intro a ha hb
      simp only [mem_inter, mem_sdiff] at ha hb
      exact hb.2.2 ha.2
  have h1 : (Y w ∩ (univ \ Sx)).card = r - s ↔ (Y w ∩ Sx).card = s := by omega
  have h2 : Y w \ (univ \ Sx) = Y w ∩ Sx := by
    ext a; by_cases ha : a ∈ Sx <;> simp [ha]
  simp only [h1, h2]

end layer

/-! ### (P2) for a stable fixed-rank label law, and for `draws` -/

theorem sum_filter_eq {ι : Type} [Fintype ι] (w : Finset ι → ℝ) (p : Finset ι → Prop)
    [DecidablePred p] : ∑ U, w U * (if p U then (1:ℝ) else 0) = ∑ U ∈ univ.filter p, w U := by
  rw [sum_filter]
  exact sum_congr rfl fun U _ => by split_ifs <;> ring

section stable
variable {Ω ι : Type} [Fintype Ω] [Fintype ι] [DecidableEq ι]

/-- **(P2)**: `pairM · P(N = 4) ≤ pairZ · ν_C` for designated exits `e ≠ f` and any `C ⊆ Sx`,
for a label law with a real stable fixed-rank weight. -/
theorem pairP2 (q : Law Ω) (Y : Ω → Finset ι) {r : ℕ} (hst : IsRealStable (genPoly (pushW q Y)))
    (hrank : ∀ w, (Y w).card = r) (Sx C : Finset ι) (hC : C ⊆ Sx)
    {e f : ι} (he : e ∈ Sx) (hf : f ∈ Sx) (hef : e ≠ f) :
    pairM q Y Sx e f C * q.avg (fun w => if (Y w ∩ Sx).card = 4 then (1:ℝ) else 0) ≤
      pairZ q Y Sx e f *
        q.avg (fun w => if (Y w ∩ Sx).card = 4 then ((Y w ∩ C).card : ℝ) else 0) := by
  have hZ0 : 0 ≤ pairZ q Y Sx e f := avg_nonneg' q fun w => by split <;> norm_num
  have hν0 : 0 ≤ q.avg (fun w => if (Y w ∩ Sx).card = 4 then
      ((Y w ∩ C).card : ℝ) else 0) := avg_nonneg' q fun w => by
    split
    · exact Nat.cast_nonneg _
    · exact le_rfl
  by_cases hr : 4 ≤ r
  swap
  · -- no layer
    have h0 : ∀ w, (Y w ∩ Sx).card ≠ 4 := by
      intro w h
      have := card_le_card (inter_subset_left : Y w ∩ Sx ⊆ Y w)
      rw [hrank w] at this
      omega
    have hM0 : pairM q Y Sx e f C = 0 :=
      sum_eq_zero fun w _ => by
        show q.mass w * (if _ then _ else _) = 0
        rw [if_neg (fun h => h0 w h.1), mul_zero]
    rw [hM0, zero_mul]
    exact mul_nonneg hZ0 hν0
  have hnn : WeightNonneg (projectCount (pushW q Y) (univ \ Sx) (r - 4)) :=
    weightNonneg_projectCount (weightNonneg_pushW q Y) _ _
  have hR : RayleighNonneg (genPoly (projectCount (pushW q Y) (univ \ Sx) (r - 4))) :=
    rayleigh_of_orZero (isRealStableOrZero_projectCount hst.isRealStableOrZero
      (fixedRank_pushW q Y fun w _ => hrank w) (weightNonneg_pushW q Y) _ _)
  have hls := fun G => layer_sum q Y hrank Sx hr G
  -- the four quantities as sums against the layer weight
  have hπ : q.avg (fun w => if (Y w ∩ Sx).card = 4 then (1:ℝ) else 0) =
      ∑ U, projectCount (pushW q Y) (univ \ Sx) (r - 4) U := by
    have := hls (fun _ => 1)
    simp only [mul_one] at this
    exact this.symm
  have hZ : pairZ q Y Sx e f = ∑ U ∈ univ.filter (fun U => e ∈ U ∧ f ∈ U),
      projectCount (pushW q Y) (univ \ Sx) (r - 4) U := by
    rw [← sum_filter_eq, hls (fun U => if e ∈ U ∧ f ∈ U then (1:ℝ) else 0)]
    unfold pairZ
    congr 1
    funext w
    by_cases h4 : (Y w ∩ Sx).card = 4
    · have i1 : (e ∈ Y w ∩ Sx ∧ f ∈ Y w ∩ Sx) ↔ (e ∈ Y w ∧ f ∈ Y w) := by
        simp only [mem_inter, he, hf, and_true]
      rw [if_pos h4]
      by_cases hU : e ∈ Y w ∧ f ∈ Y w
      · rw [if_pos ⟨h4, hU⟩, if_pos (i1.mpr hU)]
      · rw [if_neg (fun h => hU h.2), if_neg (fun h => hU (i1.mp h))]
    · rw [if_neg h4, if_neg (fun h => h4 h.1)]
  have hcardC : ∀ U : Finset ι,
      ((U ∩ C).card : ℝ) = ∑ g ∈ C, (if g ∈ U then (1:ℝ) else 0) := by
    intro U
    rw [sum_ite_mem, inter_comm, sum_const, nsmul_eq_mul, mul_one]
  have hν : q.avg (fun w => if (Y w ∩ Sx).card = 4 then ((Y w ∩ C).card : ℝ) else 0) =
      ∑ g ∈ C, ∑ U ∈ univ.filter (fun U => g ∈ U),
        projectCount (pushW q Y) (univ \ Sx) (r - 4) U := by
    have h := hls (fun U => ((U ∩ C).card : ℝ))
    have e1 : (fun w => if (Y w ∩ Sx).card = 4 then ((Y w ∩ Sx ∩ C).card : ℝ) else 0) =
        (fun w => if (Y w ∩ Sx).card = 4 then ((Y w ∩ C).card : ℝ) else 0) := by
      funext w
      rw [inter_assoc, inter_eq_right.mpr hC]
    rw [e1] at h
    rw [← h]
    simp_rw [hcardC, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun g _ => sum_filter_eq _ (fun U => g ∈ U)
  have hcardM : ∀ U : Finset ι,
      (((U ∩ C) \ {e, f}).card : ℝ) = ∑ g ∈ C \ {e, f}, (if g ∈ U then (1:ℝ) else 0) := by
    intro U
    rw [sum_ite_mem, sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext a
    simp only [mem_sdiff, mem_inter]
    tauto
  have hM : pairM q Y Sx e f C = ∑ g ∈ C \ {e, f},
      ∑ U ∈ univ.filter (fun U => e ∈ U ∧ (f ∈ U ∧ g ∈ U)),
        projectCount (pushW q Y) (univ \ Sx) (r - 4) U := by
    have h := hls (fun U => if e ∈ U ∧ f ∈ U then (((U ∩ C) \ {e, f}).card : ℝ) else 0)
    have e1 : pairM q Y Sx e f C = q.avg (fun w => if (Y w ∩ Sx).card = 4 then
        (if e ∈ Y w ∩ Sx ∧ f ∈ Y w ∩ Sx then
          (((Y w ∩ Sx ∩ C) \ {e, f}).card : ℝ) else 0) else 0) := by
      unfold pairM
      congr 1
      funext w
      rw [inter_assoc, inter_eq_right.mpr hC]
      have i1 : (e ∈ Y w ∩ Sx ∧ f ∈ Y w ∩ Sx) ↔ (e ∈ Y w ∧ f ∈ Y w) := by
        simp only [mem_inter, he, hf, and_true]
      by_cases h4 : (Y w ∩ Sx).card = 4
      · rw [if_pos h4]
        by_cases hU : e ∈ Y w ∧ f ∈ Y w
        · rw [if_pos ⟨h4, hU⟩, if_pos (i1.mpr hU)]
        · rw [if_neg (fun h => hU h.2), if_neg (fun h => hU (i1.mp h))]
      · rw [if_neg h4, if_neg (fun h => h4 h.1)]
    rw [e1, ← h]
    have e2 : ∀ U : Finset ι,
        (if e ∈ U ∧ f ∈ U then (((U ∩ C) \ {e, f}).card : ℝ) else 0) =
        ∑ g ∈ C \ {e, f}, (if e ∈ U ∧ (f ∈ U ∧ g ∈ U) then (1:ℝ) else 0) := by
      intro U
      by_cases hU : e ∈ U ∧ f ∈ U
      · rw [if_pos hU, hcardM]
        refine sum_congr rfl fun g _ => ?_
        by_cases hg : g ∈ U
        · rw [if_pos hg, if_pos ⟨hU.1, hU.2, hg⟩]
        · rw [if_neg hg, if_neg (fun h => hg h.2.2)]
      · rw [if_neg hU]
        exact (sum_eq_zero fun g _ => by rw [if_neg (fun h => hU ⟨h.1, h.2.1⟩)]).symm
    simp_rw [e2, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun g _ => sum_filter_eq _ (fun U => e ∈ U ∧ (f ∈ U ∧ g ∈ U))
  rw [hM, hπ, hZ, hν, sum_mul, mul_sum]
  calc ∑ g ∈ C \ {e, f}, (∑ U ∈ univ.filter (fun U => e ∈ U ∧ (f ∈ U ∧ g ∈ U)),
        projectCount (pushW q Y) (univ \ Sx) (r - 4) U) *
        ∑ U, projectCount (pushW q Y) (univ \ Sx) (r - 4) U
      ≤ ∑ g ∈ C \ {e, f}, (∑ U ∈ univ.filter (fun U => e ∈ U ∧ f ∈ U),
          projectCount (pushW q Y) (univ \ Sx) (r - 4) U) *
          ∑ U ∈ univ.filter (fun U => g ∈ U), projectCount (pushW q Y) (univ \ Sx) (r - 4) U := by
        refine sum_le_sum fun g hg => ?_
        have hg' := mem_sdiff.mp hg
        have hge : e ≠ g := fun h => hg'.2 (by rw [h]; simp)
        have hgf : f ≠ g := fun h => hg'.2 (by rw [h]; simp)
        exact neg3 hR hnn hef hge hgf
    _ ≤ ∑ g ∈ C, (∑ U ∈ univ.filter (fun U => e ∈ U ∧ f ∈ U),
          projectCount (pushW q Y) (univ \ Sx) (r - 4) U) *
          ∑ U ∈ univ.filter (fun U => g ∈ U), projectCount (pushW q Y) (univ \ Sx) (r - 4) U :=
        sum_le_sum_of_subset_of_nonneg sdiff_subset fun g _ _ =>
          mul_nonneg (sum_nonneg fun U _ => hnn U) (sum_nonneg fun U _ => hnn U)

end stable

section draws
variable {n : ℕ} {x : Vec (n+1)}

/-- **(P2) for `draws`.** -/
theorem pairP2_draws (P : Finset (Fin n)) (hx : x ∈ subtourLP (n+1))
    (ν : TreeDist n (internal x)) (hν : IsMaxEntropyLimit ν) (hP : P.Nonempty)
    (hp : 0 < ν.probEvent (InducesTreeOn P))
    (Sx C : Finset ((Edge n ⊕ RootLabel n) ⊕ RootLabel n)) (hC : C ⊆ Sx)
    {e f : (Edge n ⊕ RootLabel n) ⊕ RootLabel n} (he : e ∈ Sx) (hf : f ∈ Sx) (hef : e ≠ f) :
    pairM (Conditioned.draws P hx ν hp) drawSet Sx e f C *
        (Conditioned.draws P hx ν hp).avg (fun w =>
          if (drawSet w ∩ Sx).card = 4 then (1:ℝ) else 0) ≤
      pairZ (Conditioned.draws P hx ν hp) drawSet Sx e f *
        (Conditioned.draws P hx ν hp).avg (fun w =>
          if (drawSet w ∩ Sx).card = 4 then ((drawSet w ∩ C).card : ℝ) else 0) :=
  pairP2 _ drawSet (draws_stable P hx ν hν hP hp) draws_card Sx C hC he hf hef

end draws

end Reservations.Exterior.Spectral
