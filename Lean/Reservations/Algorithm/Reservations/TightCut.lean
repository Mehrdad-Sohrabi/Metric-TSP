import Reservations.WinnerGrid

/-!
# A sharper sublist estimate at small parent excess

When the omitted portion of a sublist has small mean we apply the
collision bound to that portion as a single bucket. This sharpens the
nonempty probability to 0.4913 times the sublist mass.
-/
noncomputable section
namespace Reservations.Exterior.Single
open Finset Real TSPGap TSPGap.Bernoulli Trials Exchange Trees
open Reservations.Exterior.Trees.Count Trees.Conditioned
open scoped Classical
set_option maxHeartbeats 1800000
variable {Ω I : Type} [Fintype Ω]

theorem exp_lower : 5.152 ≤ exp (1.64:ℝ) := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 1.64) 10
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  linarith only [h]

theorem tight_small {M : ℝ} (h : 0 ≤ M) (h' : M ≤ 1.64) :
    exp (-M) ≤ 1 - 0.4913*M := by
  have hl : exp (-1.64:ℝ) ≤ 1 - 0.4913*1.64 := by
    rw [exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
    linarith only [exp_lower]
  have hc := convexOn_exp.2 (Set.mem_univ (-1.64:ℝ)) (Set.mem_univ (0:ℝ))
      (show 0 ≤ M*25/41 by positivity) (show 0 ≤ 1-M*25/41 by linarith) (by ring)
  rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_zero,add_zero,
    show M*25/41*(-1.64) = -M by ring,exp_zero] at hc
  linarith only [hc,mul_le_mul_of_nonneg_left hl h]

theorem tight_one {p : ℝ} (hp : 2 ≤ p) (hp' : p ≤ 2.02) :
    exp (1-p) ≤ 0.368 - 0.36*(p-2) := by
  have h : 0 < p-1 := by linarith
  have h0 : exp (1-p) ≤ 0.368/(p-1) := by
    rw [le_div_iff₀ h,show 1-p = -(p-1) by ring,exp_neg,inv_mul_le_iff₀ (exp_pos _)]
    have h1 : p-1 ≤ exp (p-2) := by linarith only [add_one_le_exp (p-2)]
    have h2 := mul_le_mul exp_one_gt_d9.le h1 h.le (exp_pos _).le
    rw [← exp_add,show 1+(p-2) = p-1 by ring] at h2
    linarith only [h2,hp]
  refine le_trans h0 ((div_le_iff₀ h).mpr ?_)
  linarith only [hp,mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hp')]

theorem tight_empty (q : Law Ω) (N X Y : Ω → ℕ)
    (hn : ∀ w, 0 < N w) (hs : ∀ w, X w + Y w = N w)
    (ht : IndependentSum q N) (hu : IndependentSum q X) (hm : IndependentSum q Y)
    (ha : q.avg (fun w => (Y w:ℝ)*yes (N w)) ≤
      q.avg (fun w => (Y w:ℝ)) * q.avg (fun w => yes (N w)))
    {p : ℝ} (he : q.avg (fun w => (N w:ℝ)) = p) (hp : 2 ≤ p) (hp' : p ≤ 2.02) :
    0.4913*q.avg (fun w => (X w:ℝ)) ≤ (1-q.avg (fun w => empty (X w))) := by
  let M := q.avg (fun w => (X w:ℝ))
  let y := q.avg (fun w => (Y w:ℝ))
  have hM : 0 ≤ M := sum_nonneg fun w _ => mul_nonneg (q.nonneg _) (Nat.cast_nonneg _)
  have hy : 0 ≤ y := sum_nonneg fun w _ => mul_nonneg (q.nonneg _) (Nat.cast_nonneg _)
  have hpM : M + y = p := by
    unfold M y
    rw [← q.avg_add (fun w => (X w:ℝ)) (fun w => (Y w:ℝ))]
    simpa only [← Nat.cast_add,hs] using he
  by_cases h : y ≤ 0.38
  · have bound (w) : empty (X w) ≤ (Y w:ℝ)*yes (N w) + repeated (Y w) := by
      have hy1 : 0 ≤ (Y w:ℝ)*yes (N w) := mul_nonneg (Nat.cast_nonneg _) (by unfold yes; split <;> simp)
      by_cases h0 : X w = 0
      · have h1 : N w = Y w := by simpa [h0] using (hs w).symm
        rw [empty,ite_eq_left h0]
        by_cases hh : Y w = 1
        · norm_num [yes,repeated,h1,hh]
        have h3 : 2 ≤ Y w := by have := hn w; omega
        rw [repeated,ite_eq_left h3]
        linarith only [hy1]
      · rw [empty,ite_eq_right h0]
        exact add_nonneg hy1 (by unfold repeated; split <;> simp)
    have hsum := q.avg_mono bound
    rw [q.avg_add (fun w => (Y w:ℝ)*yes (N w)) (fun w => repeated (Y w))] at hsum
    have h1 : q.avg (fun w => (Y w:ℝ)*yes (N w)) ≤ y*(0.368-0.36*(p-2)) := by
      apply le_trans ha
      apply mul_le_mul_of_nonneg_left _ hy
      apply le_trans (one_cost q N ht hn)
      rw [he]
      exact tight_one hp hp'
    have h2 := repeat_cost q Y hm (rfl : q.avg (fun w => (Y w:ℝ)) = y) h (by norm_num)
    rw [rate,ite_eq_left (by norm_num : (0.38:ℝ) ≤ 0.60)] at h2
    have h3 : q.avg (fun w => empty (X w)) ≤ y*(0.5169-0.36*(p-2)) :=
      by linarith only [h1,h2,hsum]
    change 0.4913*M ≤ _
    linarith only [hpM,h3,hp',mul_le_mul_of_nonneg_right h
      (show 0 ≤ 0.5169-0.36*(p-2)-0.4913 by linarith)]
  · have hs : M ≤ 1.64 := by linarith
    linarith only [show q.avg (fun w => empty (X w)) ≤ exp (-M) from empty_cost q X hu,
      tight_small hM hs]

variable {n : ℕ} {x : Vec (n+1)} {P : Shore n}

theorem tight_exists (hx : x ∈ subtourLP (n+1)) (ν : TreeDist n (internal x))
    (hν : IsMaxEntropyLimit ν) (hP : P.Nonempty) (hp : 0 < ν.probEvent (InducesTreeOn P))
    (he : excess x P ≤ 0.02)
    {D : Finset (Edge (n+1))} (hd : D ⊆ cutEdges (P.image Fin.castSucc)) :
    let q := draws P hx ν hp
    0.4913*q.avg (fun w => (total D w:ℝ)) ≤
      (1-q.avg (fun w => empty (total D w))) := by
  let C := cutEdges (P.image Fin.castSucc)
  have he2 : excess x P < 2 := by linarith
  have h := RegionList.p_bounds hx ν hν hP he2
  have h2 : exitMean x ν P ≤ 2.02 := by
    linarith only [he,(attachment_interval hx ν hν P hP he2).2]
  exact tight_empty _ (total C) _ (total (C \ D)) (total_pos hP) (total_partition hd)
    (sampled_bernoulli P hx ν hν hP hp _) (sampled_bernoulli P hx ν hν hP hp _)
    (sampled_bernoulli P hx ν hν hP hp _) (anti_sole hx ν hν hP hp sdiff_subset)
    (cut_total P hx ν hp) h.1 h2

theorem tight_hit (hx : x ∈ subtourLP (n+1)) (ν : TreeDist n (internal x))
    (hν : IsMaxEntropyLimit ν) (hP : P.Nonempty) (hp : 0 < ν.probEvent (InducesTreeOn P))
    (he : excess x P ≤ 0.02) (S : Finset I) (D : I → Finset (Edge (n+1)))
    (hd : ∀ i ∈ S, D i ⊆ cutEdges (P.image Fin.castSucc))
    (dis : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (D i) (D j))
    (b : I → ℝ) :
    let q := draws P hx ν hp
    let m := fun i => q.avg (fun z => (total (D i) z:ℝ))
    (∀ i ∈ S, m i ≤ b i) → (∀ i ∈ S, b i ≤ 1) →
    (∑ i ∈ S, m i * (0.4913-rate (b i))) ≤
      q.avg (fun z => hit S (fun j => total (D j) z) (fun _ => 0)) := by
  intro q m h1 h2
  have sub : S.biUnion D ⊆ cutEdges (P.image Fin.castSucc) := by
    intro e he'
    obtain ⟨j,hj,h⟩ := mem_biUnion.mp he'
    exact hd j hj h
  have ht : total (S.biUnion D) = fun z => ∑ j ∈ S, total (D j) z := by
    funext z; exact count_union _ _ D dis
  have h3 := tight_exists hx ν hν hP hp he sub
  dsimp only at h3
  rw [ht] at h3
  simp only [Nat.cast_sum] at h3
  rw [q.avg_sum S (fun j z => (total (D j) z:ℝ))] at h3
  let N := fun z j => total (D j) z
  have h4 := q.avg_mono fun z => union_point S (N z)
  rw [q.avg_sub (fun z => 1-empty (∑ i ∈ S, N z i))
    (fun z => ∑ i ∈ S, repeated (N z i)),q.avg_sub (fun _ => 1)
    (fun z => empty (∑ i ∈ S, N z i)),q.avg_const,
    q.avg_sum S (fun i z => repeated (N z i))] at h4
  have h5 : (∑ i ∈ S, q.avg (fun z => repeated (N z i))) ≤ ∑ i ∈ S, m i*rate (b i) :=
    sum_le_sum fun i hi => repeat_cost q _ (sampled_bernoulli P hx ν hν hP hp (D i))
      rfl (h1 i hi) (h2 i hi)
  have hh : (∑ i ∈ S, m i*(0.4913-rate (b i))) =
      0.4913 * (∑ i ∈ S, m i) - ∑ i ∈ S, m i*rate (b i) := by
    rw [mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [hh]
  exact le_trans (sub_le_sub h3 h5) h4

end Reservations.Exterior.Single
