import Reservations.Counts

/-!
# Endpoint tests and independent thinning in the exterior estimate

For fixed counts, failure requires deletion of every singleton. The
independent deletion probabilities enter as a product. At an endpoint
of one the candidate disappears, so two endpoint tests on every sublist
suffice for arbitrary removal probabilities. A separate factorial-moment
estimate pays for the cutoff at 21.
-/

noncomputable section
namespace Reservations.Exterior.Single
open Finset
open scoped Classical

variable {I Ω : Type*} [Fintype Ω]

/-- Probability of at least one retained singleton given the realized counts. -/
def hit (S : Finset I) (N : I → ℕ) (r : I → ℝ) : ℝ :=
  1 - ∏ i ∈ S.filter (fun i => N i = 1), r i

/-- Unscaled payment as a function of removal probability. -/
def payment (s k t z : ℝ) := s * (1-z) - k * max 0 (t-z)

theorem payment_zero (s k t : ℝ) (ht : 0 ≤ t) : payment s k t 0 = s - k*t := by
  simp [payment,max_eq_right ht]

theorem payment_break (s k t : ℝ) : payment s k t t = s * (1-t) := by
  simp [payment]

theorem payment_one (s k t : ℝ) (ht : t ≤ 1) : payment s k t 1 = 0 := by
  simp [payment,max_eq_left (sub_nonpos.mpr ht)]

/-- Reserving a small amount per retained child reduces only the
    first coefficient. -/
theorem reserve_payment (s k t z ε : ℝ) :
    payment (s-ε) k t z = payment s k t z - ε * (1-z) := by
  unfold payment
  ring

theorem hit_nonneg (S : Finset I) (N : I → ℕ) (r : I → ℝ)
    (hr : ∀ i ∈ S, 0 ≤ r i ∧ r i ≤ 1) : 0 ≤ hit S N r := by
  apply sub_nonneg.mpr
  apply prod_le_one₀
  · exact fun i hi => (hr i (mem_filter.mp hi).1).1
  · exact fun i hi => (hr i (mem_filter.mp hi).1).2

theorem hit_le_sum (S : Finset I) (N : I → ℕ) (r : I → ℝ)
    (hr : ∀ i ∈ S, 0 ≤ r i ∧ r i ≤ 1) :
    hit S N r ≤ ∑ i ∈ S, (1-r i) * (N i : ℝ) := by
  induction S using Finset.induction_on with
  | empty => simp [hit]
  | @insert i S hi ih =>
    have h := hr i (mem_insert_self ..)
    have hs : ∀ j ∈ S, 0 ≤ r j ∧ r j ≤ 1 := fun j hj => hr j (mem_insert_of_mem hj)
    have h0 := hit_nonneg S N r hs
    rw [sum_insert hi]
    by_cases hn : N i = 1
    · have he : hit (insert i S) N r = 1-r i + r i * hit S N r := by
        simp only [hit,filter_insert,hn,ite_true,prod_insert (by simp [hi] : i ∉ S.filter _)]
        ring
      rw [he,hn,Nat.cast_one,mul_one]
      exact add_le_add le_rfl ((mul_le_of_le_one_left h0 h.2).trans (ih hs))
    · have he : hit (insert i S) N r = hit S N r := by simp [hit,filter_insert,hn]
      rw [he]
      exact (ih hs).trans (le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr h.2) (Nat.cast_nonneg _)))

theorem hit_drop (S : Finset I) (N : I → ℕ) (r : I → ℝ) :
    hit (S.filter fun i => r i ≠ 1) N r = hit S N r := by
  unfold hit
  congr 1
  apply prod_subset
  · exact fun _ h => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
  · intro i hi hm
    by_contra h
    exact hm (mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hi).1,h⟩,(mem_filter.mp hi).2⟩)

/-- An affine interpolation, used separately in each coordinate. -/
def mix (a x y : ℝ) := (1-a)*x + a*y

theorem mix_mono {a x y u v : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1)
    (hxu : x ≤ u) (hyv : y ≤ v) : mix a x y ≤ mix a u v :=
  add_le_add (mul_le_mul_of_nonneg_left hxu (sub_nonneg.mpr hb)) (mul_le_mul_of_nonneg_left hyv ha)

theorem mix_mul (a x y w : ℝ) : w * mix a x y = mix a (w*x) (w*y) := by
  unfold mix
  ring

theorem mix_sum (a : ℝ) (S : Finset I) (f g : I → ℝ) :
    (∑ i ∈ S, mix a (f i) (g i)) = mix a (∑ i ∈ S, f i) (∑ i ∈ S, g i) := by
  simp only [mix,mul_sum,sum_add_distrib]

theorem mix_avg (p : Law Ω) (a : ℝ) (f g : Ω → ℝ) :
    p.avg (fun w => mix a (f w) (g w)) = mix a (p.avg f) (p.avg g) := by
  unfold mix
  rw [p.avg_add (fun w => (1-a)*f w) (fun w => a*g w),p.avg_smul _ f,p.avg_smul _ g]

theorem hit_mix (S : Finset I) (N : I → ℕ) (r : I → ℝ) (i : I) (a x y : ℝ)
    (h : r i = mix a x y) :
    hit S N r = mix a (hit S N (Function.update r i x)) (hit S N (Function.update r i y)) := by
  let B := S.filter (fun j => N j = 1)
  have he (v : ℝ) : (∏ j ∈ B.erase i, Function.update r i v j) = ∏ j ∈ B.erase i, r j :=
    prod_congr rfl (fun j hj => Function.update_of_ne (mem_erase.mp hj).1 _ _)
  change 1 - ∏ j ∈ B, r j = mix a (1 - ∏ j ∈ B, Function.update r i x j)
    (1 - ∏ j ∈ B, Function.update r i y j)
  by_cases hi : i ∈ B
  · rw [← mul_prod_erase B r hi, ← mul_prod_erase B (Function.update r i x) hi,
      ← mul_prod_erase B (Function.update r i y) hi, he,he,Function.update_self,Function.update_self,h]
    unfold mix
    ring
  · rw [erase_eq_of_notMem hi] at he
    rw [he,he]
    unfold mix
    ring

/-- Interpolate separately on the two intervals. Both degenerate
    breakpoints are allowed. -/
theorem payment_mix (s k t z : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hz : 0 ≤ z) (hz' : z ≤ 1) :
    ∃ a x y : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ (x = 0 ∨ x = t) ∧ (y = t ∨ y = 1) ∧
      z = mix a x y ∧ payment s k t z = mix a (payment s k t x) (payment s k t y) := by
  by_cases hz0 : z = 0
  · exact ⟨0,0,t,le_rfl,zero_le_one,Or.inl rfl,Or.inl rfl,by simp [mix,hz0],by simp [mix,hz0]⟩
  rcases le_or_gt z t with h | h
  · have hpos : 0 < t := lt_of_lt_of_le (lt_of_le_of_ne hz (Ne.symm hz0)) h
    refine ⟨z/t,0,t,div_nonneg hz ht,(div_le_one hpos).mpr h,.inl rfl,.inl rfl,?_,?_⟩
    · simp [mix,div_mul_cancel₀ _ hpos.ne']
    rw [payment_zero _ _ _ ht,payment_break,payment,max_eq_right (sub_nonneg.mpr h)]
    unfold mix
    field_simp
    ring
  · have hpos : 0 < 1-t := sub_pos.mpr (h.trans_le hz')
    refine ⟨(z-t)/(1-t),t,1,div_nonneg (sub_nonneg.mpr h.le) hpos.le,
      (div_le_one hpos).mpr (by linarith only [hz']),.inr rfl,.inr rfl,?_,?_⟩
    · unfold mix
      field_simp
      ring
    rw [payment_break,payment_one _ _ _ ht',payment,max_eq_left (sub_nonpos.mpr h.le)]
    unfold mix
    field_simp
    ring


theorem mix_payment_sum (S : Finset I) (m s k t r : I → ℝ) (i : I) (a x y : ℝ)
    (he : payment (s i) (k i) (t i) (r i) =
      mix a (payment (s i) (k i) (t i) x) (payment (s i) (k i) (t i) y)) :
    (∑ j ∈ S, m j * payment (s j) (k j) (t j) (r j)) =
      mix a (∑ j ∈ S, m j * payment (s j) (k j) (t j) (Function.update r i x j))
        (∑ j ∈ S, m j * payment (s j) (k j) (t j) (Function.update r i y j)) := by
  rw [← mix_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : j = i
  · subst j
    rw [he, Function.update_self,Function.update_self,mix_mul]
  · rw [Function.update_of_ne h,Function.update_of_ne h]
    unfold mix
    ring

/-- Endpoint bounds only involve no thinning and the designated removal
    probability t. Zero-mass children can be omitted from the sublists. -/
def Endpoints (q : Law Ω) (p : ℝ) (S : Finset I) (N : Ω → I → ℕ)
    (m s k t : I → ℝ) : Prop :=
  ∀ U ⊆ S, ∀ r : I → ℝ, (∀ i ∈ U, r i = 0 ∨ r i = t i) →
    (∑ i ∈ U, m i * payment (s i) (k i) (t i) (r i)) ≤ p * q.avg (fun w => hit U (N w) r)

/-- Extend the two endpoint tests simultaneously to every vector of
    independent deletion probabilities. A deleted child of probability
    one is dropped from the sublist. -/
theorem interpolate (q : Law Ω) (p : ℝ) (S : Finset I) (N : Ω → I → ℕ)
    (m s k t : I → ℝ) (ht : ∀ i ∈ S, 0 ≤ t i ∧ t i ≤ 1)
    (bound : Endpoints q p S N m s k t) (z : I → ℝ)
    (hz : ∀ i ∈ S, 0 ≤ z i ∧ z i ≤ 1) :
    (∑ i ∈ S, m i * payment (s i) (k i) (t i) (z i)) ≤
      p * q.avg (fun w => hit S (N w) z) := by
  suffices main : ∀ U ⊆ S, ∀ r : I → ℝ, (∀ i ∈ S, 0 ≤ r i ∧ r i ≤ 1) →
      (∀ i ∈ S, i ∉ U → r i = 0 ∨ r i = t i ∨ r i = 1) →
      (∑ i ∈ S, m i * payment (s i) (k i) (t i) (r i)) ≤
        p * q.avg (fun w => hit S (N w) r) from
    main S Subset.rfl z hz (fun _ h hn => (hn h).elim)
  intro U
  induction U using Finset.induction_on with
  | empty =>
    intro _ r _ ho
    have h := bound (S.filter fun i => r i ≠ 1) (filter_subset ..) r (by
      intro i hi
      obtain ⟨hi',he⟩ := mem_filter.mp hi
      rcases ho i hi' (notMem_empty _) with h|h|h
      · exact .inl h
      · exact .inr h
      · exact (he h).elim)
    simp_rw [hit_drop] at h
    refine le_trans (le_of_eq (Eq.symm (sum_subset (filter_subset ..) ?_))) h
    intro i hi hm
    have h1 : r i = 1 := by by_contra h1; exact hm (mem_filter.mpr ⟨hi,h1⟩)
    rw [h1,payment_one _ _ _ (ht i hi).2, mul_zero]
  | @insert i U hi ih =>
    intro hsub r hr ho
    have his := hsub (mem_insert_self ..)
    obtain ⟨a,x,y,ha,ha',hx,hy,he,hm⟩ :=
      payment_mix (s i) (k i) (t i) (r i) (ht i his).1 (ht i his).2 (hr i his).1 (hr i his).2
    have recur (v : ℝ) (hv : v = 0 ∨ v = t i ∨ v = 1) :
        (∑ j ∈ S, m j * payment (s j) (k j) (t j) (Function.update r i v j)) ≤
          p * q.avg (fun w => hit S (N w) (Function.update r i v)) := by
      apply ih (fun _ h => hsub (mem_insert_of_mem h))
      · intro j hj
        by_cases eq : j = i
        · subst j
          rw [Function.update_self]
          rcases hv with rfl|rfl|rfl
          · exact ⟨le_rfl,zero_le_one⟩
          · exact ht i his
          · exact ⟨zero_le_one,le_rfl⟩
        · rw [Function.update_of_ne eq]
          exact hr j hj
      · intro j hj hm
        by_cases eq : j = i
        · subst j
          rw [Function.update_self]
          exact hv
        · rw [Function.update_of_ne eq]
          exact ho j hj (by simp [eq,hm])
    rw [mix_payment_sum S m s k t r i a x y hm,
      funext (fun w => hit_mix S (N w) r i a x y he),
      mix_avg q a (fun w => hit S (N w) (Function.update r i x))
        (fun w => hit S (N w) (Function.update r i y)),mix_mul]
    exact mix_mono ha ha' (recur x (hx.imp_right Or.inl)) (recur y (.inr hy))

/-- Apply the cutoff once to the union over the sublist. Each lost
    contribution is charged to a retained mark on that same outcome. -/
theorem cutoff (q : Law Ω) (p : ℝ) (hp : 0 ≤ p) (S : Finset I)
    (N : Ω → I → ℕ) (all : Ω → ℕ) (m s k t : I → ℝ)
    (ht : ∀ i ∈ S, 0 ≤ t i ∧ t i ≤ 1) (bound : Endpoints q p S N m s k t)
    (tail : ∀ i ∈ S, p * q.avg (fun w => if 21 < all w then (N w i : ℝ) else 0) ≤
      m i / 1000000) (z : I → ℝ) (hz : ∀ i ∈ S, 0 ≤ z i ∧ z i ≤ 1) :
    (∑ i ∈ S, m i * payment (s i-1/1000000) (k i) (t i) (z i)) ≤
      p * q.avg (fun w => if 21 < all w then 0 else hit S (N w) z) := by
  let Z := fun i w => if 21 < all w then (N w i : ℝ) else 0
  let G := fun w => if 21 < all w then 0 else hit S (N w) z
  have point (w) : hit S (N w) z ≤ G w + ∑ i ∈ S, (1 - z i) * Z i w := by
    by_cases h : 21 < all w
    · simpa only [G,Z,h,ite_true,zero_add] using hit_le_sum S (N w) z hz
    · simp [G,Z,h]
  have h := (interpolate q p S N m s k t ht bound z hz).trans
    (mul_le_mul_of_nonneg_left (q.avg_mono point) hp)
  rw [q.avg_add G (fun w => ∑ i ∈ S, (1 - z i) * Z i w),
    q.avg_sum S (fun i w => (1-z i)*Z i w),mul_add,mul_sum] at h
  simp only [reserve_payment,mul_sub (m _) (payment _ _ _ _) _,sum_sub_distrib]
  refine sub_le_iff_le_add.mpr (h.trans (add_le_add le_rfl (sum_le_sum ?_)))
  intro i hi
  rw [q.avg_smul _ (Z i)]
  have he := mul_le_mul_of_nonneg_left (tail i hi) (sub_nonneg.mpr (hz i hi).2)
  unfold Z
  linarith only [he]

end Reservations.Exterior.Single
