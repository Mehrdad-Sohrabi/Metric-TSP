import Reservations.SmallImprove

/-!
# The two-pole bonus

Above the pole cap the remaining children have total mean at most
e + 0.30. Tangent lines for the exponential give exact rational proofs
of both the 1.08 bracket and the additional 0.160 at target shares.
The probability bound includes the loss for discarding samples with
more than 21 exterior occurrences.
-/

noncomputable section
namespace Reservations.Exterior.Single
open Finset TSPGap Trees Real
open Reservations.Exterior.Trees.Count
open Trees.Conditioned
open scoped Classical
set_option maxHeartbeats 1200000

theorem exp70 : (0.496:ℝ) ≤ exp (-0.70) := by
  rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _)]
  have h10 : ((0.496:ℝ)*exp 0.70)^10 ≤ 1 := by
    rw [mul_pow,← Real.exp_nat_mul]
    norm_num
    rw [show (7:ℝ) = (7:ℕ)*1 by norm_num, exp_nat_mul]
    linarith only [pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le 7]
  by_contra! h
  exact h10.not_gt (one_lt_pow₀ h (by decide))

theorem exp50 : (0.6065:ℝ) ≤ exp (-0.50) := by
  rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _)]
  have h2 : ((0.6065:ℝ)*exp 0.50)^2 ≤ 1 := by
    rw [mul_pow,← Real.exp_nat_mul]
    norm_num
    linarith only [exp_one_lt_d9]
  by_contra! h
  exact h2.not_gt (one_lt_pow₀ h (by decide))

theorem exp_tangent {x y a : ℝ} (h : a ≤ exp (-y)) (hxy : x ≤ y) :
    a * (1+y-x) ≤ exp (-x) := by
  calc
    _ ≤ exp (-y) * (1+y-x) := mul_le_mul_of_nonneg_right h (by linarith)
    _ ≤ exp (-y) * exp (y-x) :=
      mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp (y-x)]) (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring

theorem bracket_at_end {x M e p : ℝ} (hx : 0 ≤ x) (hM : x ≤ M) (hm : M ≤ e+0.30)
    (he : 0 ≤ e) (he' : e ≤ 0.4) (hp : 2+e/2 ≤ p) :
    2.2 * F x 0.70 ≤ p * F x M := by
  have hx7 : x ≤ 0.70 := by linarith
  have hn : 0 ≤ F x M := by
    have hl : 0.496 ≤ exp (-x) := exp70.trans (Real.exp_le_exp.mpr (by linarith))
    have h1 : 1-0.70/4 ≤ 1-(M-x)/4 := by linarith
    have hh := mul_le_mul hl h1 (by norm_num) (exp_pos _).le
    unfold F
    linarith
  have hu : F x 0.70 ≤ 1 := by
    have h1 : exp (-x) ≤ 1 := exp_le_one_iff.mpr (by linarith)
    unfold F
    linarith only [h1, hx7, mul_nonneg (exp_pos (-x)).le (sub_nonneg.mpr hx7)]
  have hl : F x 0.70 + (0.4-e)/4 ≤ F x M := by
    unfold F
    have hh : M ≤ 0.70 := by linarith
    linarith only [hm,mul_nonneg (exp_pos (-x)).le (sub_nonneg.mpr hh)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hp hn)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (by linarith))
  linarith only [mul_nonneg (sub_nonneg.mpr he') (show 0 ≤ 1+e/4-F x 0.70 by linarith)]

theorem bracket_base {x M e p : ℝ} (hx : 0 ≤ x) (hM : x ≤ M) (hm : M ≤ e+0.30)
    (he : 0 ≤ e) (he' : e ≤ 0.4) (hp : 2+e/2 ≤ p) :
    1.08 < p * F x M - 1/1000000 := by
  have hx7 : x ≤ 0.70 := by linarith
  have hl : 0.496 ≤ F x 0.70 := by
    have hh := mul_le_mul_of_nonneg_right (exp_tangent exp70 hx7)
      (by linarith only [hx] : 0 ≤ 1-(0.70-x)/4)
    unfold F
    linarith only [hh,sub_nonneg.mpr hx7,mul_nonneg hx (sub_nonneg.mpr hx7)]
  linarith only [hl,bracket_at_end hx hM hm he he' hp]

def targetFloor (b : ℝ) :=
  0.6065 * (1+0.5-b) * (1-(0.70-b)/4) - (0.70-b)/4

theorem target_floor {x b : ℝ} (hx : 0 ≤ x) (hb : x ≤ b) (hb' : b ≤ 0.50) :
    targetFloor b ≤ F x 0.70 := by
  have hl := mul_le_mul_of_nonneg_right (exp_tangent exp50 (hb.trans hb'))
    (by linarith only [hx] : 0 ≤ 1-(0.70-x)/4)
  unfold targetFloor F
  linarith only [hl,hb,mul_nonneg (sub_nonneg.mpr hb) (show 0 ≤ b+x by linarith)]

theorem target_recip {b : ℝ} (hb : 0.335 ≤ b) (hb' : b ≤ 0.50) :
    0.160/(1-0.62*b) ≤ 0.141 + 0.182*b := by
  apply (div_le_iff₀ (by linarith : 0 < 1-0.62*b)).mpr
  linarith only [hb,hb',mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hb')]

theorem target_polynomial {b : ℝ} (hb : 0.335 ≤ b) (hb' : b ≤ 0.50) :
    1 - 0.516*b + 0.132/0.725 + (0.141+0.182*b) + 0.0005 < 2.2 * targetFloor b := by
  unfold targetFloor
  linarith only [hb,hb',mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hb')]

theorem target_gain {x M e p b s k t z : ℝ}
    (hx : 0 ≤ x) (hM : x ≤ M) (hm : M ≤ e+0.30)
    (he : 0 ≤ e) (he' : e ≤ 0.4) (hp : 2+e/2 ≤ p)
    (hxb : x ≤ b) (hb : 0.335 ≤ b) (hb' : b ≤ 0.50)
    (hs : s ≤ 1-0.516*b+0.132/0.725) (hk : 0 ≤ k) (hz : z ≤ 0.62*b) :
    payment (s-1/1000000) k t z + 0.160 ≤
      (1-z) * (p * F x M - 1/1000000) := by
  have h1 : s + 0.160/(1-0.62*b) ≤ p * F x M := by
    linarith only [hs,target_recip hb hb',target_polynomial hb hb', target_floor hx hxb hb',
      bracket_at_end hx hM hm he he' hp]
  have h2 := (le_sub_iff_add_le'.mpr h1)
  have h3 := (div_le_iff₀ (by linarith : 0 < 1-0.62*b)).mp h2
  have h4 := mul_le_mul_of_nonneg_left (show 1-0.62*b ≤ 1-z by linarith)
    (show 0 ≤ p*F x M-s from le_trans (by apply div_nonneg <;> linarith) h2)
  unfold payment
  linarith only [h3,h4,mul_nonneg hk (le_max_left 0 (t-z))]


variable {I Ω : Type} [Fintype Ω] {n : ℕ} {x : Vec (n+1)}

theorem drop_tail (q : Law Ω) (p : ℝ) (hp : 0 ≤ p) (S : Finset I)
    (N : Ω → I → ℕ) (all : Ω → ℕ) (m z : I → ℝ) (hz : ∀ i ∈ S, 0 ≤ z i ∧ z i ≤ 1)
    (tail : ∀ i ∈ S, p * q.avg (fun w => if 21 < all w then (N w i : ℝ) else 0) ≤
      m i / 1000000) :
    p * q.avg (fun w => hit S (N w) z) ≤
      p * q.avg (fun w => if 21 < all w then 0 else hit S (N w) z) +
      ∑ i ∈ S, (1-z i) * (m i / 1000000) := by
  let Z := fun i w => if 21 < all w then (N w i : ℝ) else 0
  let G := fun w => if 21 < all w then 0 else hit S (N w) z
  have point (w) : hit S (N w) z ≤ G w + ∑ i ∈ S, (1 - z i) * Z i w := by
    by_cases h : 21 < all w
    · simpa only [G,Z,h,ite_true,zero_add] using hit_le_sum S (N w) z hz
    · simp [G,Z,h]
  have h := mul_le_mul_of_nonneg_left (q.avg_mono point) hp
  rw [q.avg_add G (fun w => ∑ i ∈ S, (1 - z i) * Z i w),
    q.avg_sum S (fun i w => (1-z i)*Z i w),mul_add,mul_sum] at h
  refine h.trans (add_le_add le_rfl (sum_le_sum ?_))
  intro i hi
  rw [q.avg_smul _ (Z i),mul_left_comm]
  exact mul_le_mul_of_nonneg_left (tail i hi) (sub_nonneg.mpr (hz i hi).2)

/-- Inclusion-exclusion with the cutoff on the entire region. The
    sublist and all probabilities may be chosen afresh at every height. -/
theorem graph_cutoff_pairs (P : Finset (Fin n)) (hx : x ∈ subtourLP (n+1))
    (ν : TreeDist n (internal x)) (hν : IsMaxEntropyLimit ν) (hP : P.Nonempty)
    (hp : 0 < ν.probEvent (InducesTreeOn P)) (he : excess x P < 2)
    (S : Finset I) (D : I → Finset (Edge (n+1)))
    (hd : ∀ i ∈ S, D i ⊆ cutEdges (P.image Fin.castSucc))
    (dis : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (D i) (D j))
    (r : I → ℝ) (hr : ∀ i ∈ S, 0 ≤ r i ∧ r i ≤ 1) :
    let q := draws P hx ν hp
    let m := fun i => q.avg (fun z => (total (D i) z:ℝ))
    let p := exitMean x ν P
    (∑ i ∈ S, m i) ≤ 0.70 →
    (∑ i ∈ S, m i * ((1-r i) * (p * F (m i) (∑ j ∈ S, m j) - 1/1000000))) ≤
      p * q.avg (fun z => if 21 < total (cutEdges (P.image Fin.castSucc)) z then 0
        else hit S (fun j => total (D j) z) r) := by
  intro q m p hM
  have p0 : 0 ≤ p := by
    unfold p
    rw [← cut_total P hx ν hp]
    exact sum_nonneg fun i _ => mul_nonneg (q.nonneg _) (Nat.cast_nonneg _)
  have h1 := mul_le_mul_of_nonneg_left (graph_pairs P hx ν hν hP hp S D hd dis r hr hM) p0
  have h2 := drop_tail q p p0 S (fun z i => total (D i) z)
    (total (cutEdges (P.image Fin.castSucc))) m r hr
    (fun i hi => cutoff21 P hx ν hν hP hp he (hd i hi))
  refine le_trans ?_ (sub_le_iff_le_add.mpr (h1.trans h2))
  rw [mul_sum,← sum_sub_distrib]
  exact le_of_eq (sum_congr rfl fun _ _ => by unfold m p q; ring)

def targeted (b : ℝ) : Prop := 0.335 < b ∧ b < 0.50

/-- The full target bonus, including the 21-exit cutoff. The two poles
    were excluded when choosing S. Its LP mass is bounded by e+0.30. -/
theorem pole_bonus (P : Finset (Fin n)) (hx : x ∈ subtourLP (n+1))
    (ν : TreeDist n (internal x)) (hν : IsMaxEntropyLimit ν) (hP : P.Nonempty)
    (hp : 0 < ν.probEvent (InducesTreeOn P)) (he : excess x P ≤ 0.4)
    (S : Finset I) (D : I → Finset (Edge (n+1)))
    (hd : ∀ i ∈ S, D i ⊆ cutEdges (P.image Fin.castSucc))
    (dis : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (D i) (D j))
    (b : I → ℝ) (hb : ∀ i ∈ S, lpCost (indicator (D i)) x = b i)
    (hB : (∑ i ∈ S, b i) ≤ excess x P + 0.30)
    (s k t r : I → ℝ) (hr : ∀ i ∈ S, 0 ≤ r i ∧ r i ≤ 1)
    (hz : ∀ i ∈ S, targeted (b i) → r i ≤ 0.62*b i) (hk : ∀ i ∈ S, 0 ≤ k i)
    (hs : ∀ i ∈ S, if targeted (b i) then s i ≤ 1-0.516*b i+0.132/0.725 else s i ≤ 1) :
    let q := draws P hx ν hp
    let m := fun i => q.avg (fun z => (total (D i) z:ℝ))
    (∑ i ∈ S, m i * (payment (s i-1/1000000) (k i) (t i) (r i) +
       if targeted (b i) then 0.160 else 0)) ≤
      exitMean x ν P * q.avg (fun z => if 21 < total (cutEdges (P.image Fin.castSucc)) z then 0
        else hit S (fun j => total (D j) z) r) := by
  intro q m
  have he2 : excess x P < 2 := by linarith
  have he0 : 0 ≤ excess x P := sub_nonneg.mpr
    (hx.2.2 _ (hP.image _) (fun h => last_not_mem P (h.symm ▸ mem_univ _)))
  have hmb (i) (hi : i ∈ S) : m i ≤ b i := (decrease P hx ν hν hP hp (hd i hi)).trans_eq (hb i hi)
  have hM := (sum_le_sum hmb).trans hB
  have hp2 := (attachment_interval hx ν hν P hP he2).1
  have hn (i) (_ : i ∈ S) : 0 ≤ m i :=
    sum_nonneg fun z _ => mul_nonneg (q.nonneg _) (Nat.cast_nonneg _)
  refine le_trans (sum_le_sum ?_) (graph_cutoff_pairs P hx ν hν hP hp he2 S D hd dis r hr
    (by linarith only [hM,he]))
  intro i hi
  apply mul_le_mul_of_nonneg_left _ (hn i hi)
  have hle := hs i hi
  by_cases h : targeted (b i)
  · rw [ite_eq_left h] at hle ⊢
    exact target_gain (hn i hi) (single_le_sum hn hi) hM he0 he hp2 (hmb i hi)
      h.1.le h.2.le hle (hk i hi) (hz i hi h)
  · rw [ite_eq_right h] at hle ⊢
    have h1 := bracket_base (hn i hi) (single_le_sum hn hi) hM he0 he hp2
    rw [add_zero,payment,mul_comm (1-r i)]
    refine le_trans (sub_le_self _ (mul_nonneg (hk i hi) (le_max_left _ _))) ?_
    exact mul_le_mul_of_nonneg_right (by linarith only [h1,hle]) (sub_nonneg.mpr (hr i hi).2)

end Reservations.Exterior.Single
