import RecursiveTSP.Exterior

/-!
Independent red and blue successes in Appendix C. We prove the rational
one-success bound directly by induction. This avoids using a Poisson
comparison or an analytic estimate for the exponential.
-/

noncomputable section

namespace RecursiveTSP.Exterior

open Finset

section Coins

variable {I : Type*} [DecidableEq I]

/-- Probability of no successes. -/
def zeroHits (s : Finset I) (p : I → ℝ) := ∏ i ∈ s, (1 - p i)

/-- Probability of a sole success of a specified color. Each trial i has
success probability p i, of which r i is allocated to the specified color. -/
def sole (s : Finset I) (p r : I → ℝ) :=
  ∑ i ∈ s, r i * zeroHits (s.erase i) p

private theorem sole_insert {s : Finset I} {i : I} (hi : i ∉ s) (p r : I → ℝ) :
    sole (insert i s) p r = r i * zeroHits s p + (1-p i)*sole s p r := by
  unfold sole
  rw [sum_insert hi, erase_insert hi, mul_sum]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  rw [erase_insert_of_ne (show i ≠ j by grind)]
  unfold zeroHits
  rw [prod_insert (by simp [hi])]
  ring

omit [DecidableEq I] in
theorem zeroHits_nonneg {s : Finset I} {p : I → ℝ} (hp : ∀ i ∈ s, p i ≤ 1) :
    0 ≤ zeroHits s p :=
  prod_nonneg fun i hi => sub_nonneg.mpr (hp i hi)

omit [DecidableEq I] in
theorem zeroHits_lower {s : Finset I} {p : I → ℝ}
    (hp : ∀ i ∈ s, p i ∈ Set.Icc (0:ℝ) 1) :
    1-(∑ i ∈ s, p i) ≤ zeroHits s p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zeroHits]
  | @insert i s hi ih =>
    rw [sum_insert hi, show zeroHits (insert i s) p = (1-p i)*zeroHits s p by
      exact prod_insert hi (f := fun j => 1-p j)]
    have hp' : ∀ j ∈ s, p j ∈ Set.Icc (0:ℝ) 1 :=
      fun j hj => hp j (mem_insert_of_mem hj)
    obtain ⟨hl,hu⟩ := hp i (mem_insert_self ..)
    linarith only [mul_le_mul_of_nonneg_left (ih hp') (sub_nonneg.mpr hu),
      mul_nonneg hl (sum_nonneg fun j hj => (hp' j hj).1)]

theorem sole_nonneg {s : Finset I} {p r : I → ℝ}
    (hp : ∀ i ∈ s, p i ≤ 1) (hr : ∀ i ∈ s, 0 ≤ r i) :
    0 ≤ sole s p r :=
  sum_nonneg fun i hi => mul_nonneg (hr i hi)
    (zeroHits_nonneg fun j hj => hp j (mem_of_mem_erase hj))

private theorem rational_step {p q H P : ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p+q ≤ 1)
    (hH : 0 ≤ H) (hP : 1-q ≤ P)
    (hM : 2-q-H ≤ 2*P) (hB : q*(2-q) ≤ (2+q)*H) :
    (p+q)*(2-(p+q)) ≤ (2+(p+q))*(p*P + (1-p)*H) := by
  have h₁ : 0 < 2+q := by linarith
  have h₂ : 0 ≤ 2+(p+q) := by linarith
  by_cases hc : 3*p ≤ 2
  · apply le_of_mul_le_mul_left _ h₁
    have h₃ : 0 ≤ (q-1)^2 + 3 := by positivity
    linarith only [
      mul_le_mul_of_nonneg_left hM (mul_nonneg (mul_nonneg h₁.le h₂) hp),
      mul_le_mul_of_nonneg_left hB (mul_nonneg h₂ (sub_nonneg.mpr hc)),
      mul_nonneg (sq_nonneg p) h₃, mul_nonneg hp (pow_nonneg hq 3)]
  · have hlo : (4:ℝ)/9 ≤ p*P + (1-p)*H := by
      linarith only [mul_le_mul_of_nonneg_left hP hp,
        mul_le_mul_of_nonneg_left hpq hp, mul_nonneg (show 0 ≤ 1-p by linarith) hH,
        sq_nonneg (p-2/3), hc]
    linarith only [mul_le_mul_of_nonneg_left hlo h₂, sq_nonneg (p+q-7/9)]

/-- The law of zero or one successes, with a rational lower bound for one. -/
theorem sole_law {s : Finset I} {p : I → ℝ}
    (hp : ∀ i ∈ s, p i ∈ Set.Icc (0:ℝ) 1) (h : (∑ i ∈ s, p i) ≤ 1) :
    let q := ∑ i ∈ s, p i
    let P := zeroHits s p
    let H := sole s p p
    P + H ≤ 1 ∧ 2-q-H ≤ 2*P ∧ q*(2-q) ≤ (2+q)*H := by
  induction s using Finset.induction_on with
  | empty => simp [sole,zeroHits]
  | @insert i s hi ih =>
    have hp' : ∀ j ∈ s, p j ∈ Set.Icc (0:ℝ) 1 :=
      fun j hj => hp j (mem_insert_of_mem hj)
    obtain ⟨hl,hu⟩ := hp i (mem_insert_self ..)
    dsimp only
    rw [sum_insert hi] at h ⊢
    rw [sole_insert hi, show zeroHits (insert i s) p = (1-p i)*zeroHits s p
      by exact prod_insert hi (f := fun j => 1-p j)]
    have hH := sole_nonneg (fun j hj => (hp' j hj).2) (fun j hj => (hp' j hj).1)
    obtain ⟨ht,hM,hB⟩ := ih hp' (by linarith)
    exact ⟨by linarith only [ht,mul_nonneg hl hH],
      by linarith only [hM,mul_le_mul_of_nonneg_left ht hl],
      rational_step hl (sum_nonneg fun j hj => (hp' j hj).1) h hH (zeroHits_lower hp') hM hB⟩

/-- The red first-moment lower bound. -/
theorem sole_red_moment {s : Finset I} {p r : I → ℝ}
    (hp : ∀ i ∈ s, p i ∈ Set.Icc (0:ℝ) 1)
    (hr : ∀ i ∈ s, 0 ≤ r i) (h : (∑ i ∈ s, p i) ≤ 1) :
    (∑ i ∈ s, r i) * (2 - (∑ i ∈ s, p i) - sole s p p) ≤ 2*sole s p r := by
  have h₁ := (sole_law hp h).2.1
  have h₂ : (∑ i ∈ s, r i)*zeroHits s p ≤ sole s p r := by
    rw [sum_mul]
    refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hr i hi)
    have hz := zeroHits_nonneg (p := p) (s := s.erase i)
      (fun j hj => (hp j (mem_of_mem_erase hj)).2)
    have he : (1-p i)*zeroHits (s.erase i) p = zeroHits s p :=
      mul_prod_erase s (fun j => 1-p j) hi
    linarith only [he,mul_nonneg (hp i hi).1 hz]
  linarith only [h₂,mul_le_mul_of_nonneg_left h₁ (sum_nonneg hr)]

private theorem no_blue_factor {s : Finset I} {p r blue v : I → ℝ}
    (he : ∀ i ∈ s, (1-blue i)*v i = r i)
    (hb : ∀ i ∈ s, blue i = p i - r i) :
    zeroHits s blue * sole s v v = sole s p r := by
  unfold sole
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' : (1-blue i)*zeroHits (s.erase i) blue = zeroHits s blue :=
    mul_prod_erase s (fun j => 1-blue j) hi
  have he' : zeroHits (s.erase i) blue * zeroHits (s.erase i) v =
      zeroHits (s.erase i) p := by
    unfold zeroHits
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun j hj => ?_
    linarith only [he j (mem_of_mem_erase hj),hb j (mem_of_mem_erase hj)]
  rw [← hi', ← he i hi, ← he']
  ring

private theorem conditional_lower {m b H : ℝ}
    (hb : 0 ≤ b) (hbm : b ≤ m) (hm : m ≤ 1) (hH : m*(2-m) ≤ (2+m)*H) :
    b*(2-b) ≤ (2+b)*H ∨ (2/3 ≤ b ∧ 1 ≤ 3*H) := by
  rcases le_total b (2/3) with hl | hl
  · left
    have h : 0 ≤ 4-2*m-2*b-b*m := by
      linarith only [hl,hm,mul_le_mul_of_nonneg_left hm hb]
    apply le_of_mul_le_mul_left _ (show 0 < 2+m by linarith)
    linarith only [mul_nonneg (sub_nonneg.mpr hbm) h,
      mul_le_mul_of_nonneg_left hH (show 0 ≤ 2+b by linarith)]
  · right
    refine ⟨hl, ?_⟩
    apply le_of_mul_le_mul_left _ (show 0 < 2+m by linarith)
    linarith only [hH,mul_nonneg (sub_nonneg.mpr (hl.trans hbm)) (sub_nonneg.mpr hm)]

/-- Conditioning on no blue successes. For red mean at least 2/3
the constant 1/3 conditional bound suffices. -/
theorem sole_red_cond {s : Finset I} {p r : I → ℝ}
    (hp : ∀ i ∈ s, p i ∈ Set.Icc (0:ℝ) 1)
    (hr : ∀ i ∈ s, 0 ≤ r i) (hrp : ∀ i ∈ s, r i ≤ p i)
    (h : (∑ i ∈ s, p i) ≤ 1) :
    let b := ∑ i ∈ s, r i
    let q := ∑ i ∈ s, p i
    b*(2-b)*(1-q+b) ≤ (2+b)*sole s p r ∨
      (2/3 ≤ b ∧ 1-q+b ≤ 3*sole s p r) := by
  let b := ∑ i ∈ s, r i
  let q := ∑ i ∈ s, p i
  have hb : 0 ≤ b := sum_nonneg hr
  have hbq : b ≤ q := sum_le_sum hrp
  have hq : q ≤ 1 := h
  change b*(2-b)*(1-q+b) ≤ (2+b)*sole s p r ∨ (2/3 ≤ b ∧ 1-q+b ≤ 3*sole s p r)
  rcases hb.eq_or_lt with hb | hb
  · left
    rw [← hb]
    linarith only [sole_nonneg (fun i hi => (hp i hi).2) hr]
  let blue := fun i => p i-r i
  let v := fun i => r i/(1-blue i)
  have hblue : ∀ i ∈ s, 0 ≤ blue i := fun i hi => sub_nonneg.mpr (hrp i hi)
  have htot : (∑ i ∈ s, blue i) = q-b := sum_sub_distrib p r
  have hd : ∀ i ∈ s, 1-q+b ≤ 1-blue i := by
    intro i hi
    linarith only [htot,single_le_sum hblue hi]
  have hu : ∀ i ∈ s, 0 < 1-blue i := fun i hi => by linarith [hd i hi]
  have he : ∀ i ∈ s, (1-blue i)*v i = r i :=
    fun i hi => mul_div_cancel₀ (r i) (hu i hi).ne'
  have hv : ∀ i ∈ s, v i ∈ Set.Icc (0:ℝ) 1 := by
    intro i hi
    refine ⟨div_nonneg (hr i hi) (hu i hi).le, (div_le_one (hu i hi)).mpr ?_⟩
    unfold blue
    linarith only [(hp i hi).2]
  have hsum : b ≤ ∑ i ∈ s, v i := by
    refine sum_le_sum fun i hi => ?_
    linarith only [he i hi, mul_nonneg (hblue i hi) (hv i hi).1]
  have hsum' : (∑ i ∈ s, v i) ≤ 1 := by
    have h₀ : (1-q+b)*(∑ i ∈ s, v i) ≤ b := by
      rw [mul_sum]
      refine sum_le_sum fun i hi => ?_
      rw [← he i hi]
      exact mul_le_mul_of_nonneg_right (hd i hi) (hv i hi).1
    apply le_of_mul_le_mul_left _ (show 0 < 1-q+b by linarith)
    linarith only [h₀,hq]
  have hn : 1-q+b ≤ zeroHits s blue := by
    have hbc : ∀ i ∈ s, blue i ∈ Set.Icc (0:ℝ) 1 :=
      fun i hi => ⟨hblue i hi, by linarith [hu i hi]⟩
    linarith only [htot,zeroHits_lower hbc]
  have hn₀ : 0 ≤ zeroHits s blue := by linarith
  rw [← no_blue_factor (p := p) he (fun _ _ => rfl)]
  rcases conditional_lower hb.le hsum hsum' (sole_law hv hsum').2.2 with h₁ | ⟨h₁,h₂⟩
  · left
    linarith only [mul_le_mul_of_nonneg_left h₁ hn₀,
      mul_le_mul_of_nonneg_left hn (mul_nonneg hb.le (show 0 ≤ 2-b by linarith))]
  · exact Or.inr ⟨h₁, by linarith only [hn,mul_le_mul_of_nonneg_left h₂ hn₀]⟩

omit [DecidableEq I] in
private theorem zeroHits_change {s : Finset I} {p q : I → ℝ}
    (hp : ∀ i ∈ s, p i ≤ 1) (hq : ∀ i ∈ s, 0 ≤ q i)
    (h : ∀ i ∈ s, q i ≤ p i) :
    zeroHits s q - zeroHits s p ≤ ∑ i ∈ s, (p i-q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zeroHits]
  | @insert i s hi ih =>
    have hp' : ∀ j ∈ s, p j ≤ 1 := fun j hj => hp j (mem_insert_of_mem hj)
    have hq' : ∀ j ∈ s, 0 ≤ q j := fun j hj => hq j (mem_insert_of_mem hj)
    have h' : ∀ j ∈ s, q j ≤ p j := fun j hj => h j (mem_insert_of_mem hj)
    have h₀ : zeroHits s q ≤ 1 := by
      apply prod_le_one₀
      · exact fun j hj => sub_nonneg.mpr ((h' j hj).trans (hp' j hj))
      · exact fun j hj => sub_le_self _ (hq' j hj)
    have h₁ : 0 ≤ ∑ j ∈ s, (p j-q j) := sum_nonneg fun j hj => sub_nonneg.mpr (h' j hj)
    have hi' := mem_insert_self i s
    have h₂ := (hq i hi').trans (h i hi')
    rw [sum_insert hi,
      show zeroHits (insert i s) p = (1-p i)*zeroHits s p by exact prod_insert hi (f := fun j => 1-p j),
      show zeroHits (insert i s) q = (1-q i)*zeroHits s q by exact prod_insert hi (f := fun j => 1-q j)]
    linarith only [mul_le_mul_of_nonneg_left (ih hp' hq' h') (sub_nonneg.mpr (hp i hi')),
      mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr (h i hi')), mul_nonneg h₂ h₁]

/-- Removing success mass at most g can increase the probability of a sole
red success by at most the product of g and the retained red mean. -/
theorem undo_thinning {s : Finset I} {p q a r : I → ℝ} {g : ℝ}
    (hp : ∀ i ∈ s, p i ≤ 1) (hq : ∀ i ∈ s, 0 ≤ q i)
    (h : ∀ i ∈ s, q i ≤ p i) (hr : ∀ i ∈ s, 0 ≤ r i)
    (ha : ∀ i ∈ s, r i ≤ a i)
    (hh : (∑ i ∈ s, p i)-(∑ i ∈ s, q i) ≤ g) :
    sole s q r - g*(∑ i ∈ s, r i) ≤ sole s p a := by
  unfold sole
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun i hi => ?_
  have h₀ : zeroHits (s.erase i) q - zeroHits (s.erase i) p ≤ g := by
    apply (zeroHits_change (fun j hj => hp j (mem_of_mem_erase hj))
      (fun j hj => hq j (mem_of_mem_erase hj)) (fun j hj => h j (mem_of_mem_erase hj))).trans
    rw [← sum_sub_distrib] at hh
    exact (sum_le_sum_of_subset_of_nonneg (erase_subset i s)
      (fun j hj _ => sub_nonneg.mpr (h j hj))).trans hh
  have h₁ := zeroHits_nonneg (s := s.erase i) (p := p)
    (fun j hj => hp j (mem_of_mem_erase hj))
  linarith only [mul_le_mul_of_nonneg_left h₀ (hr i hi),
    mul_le_mul_of_nonneg_right (ha i hi) h₁]

omit [DecidableEq I] in
private theorem choose_color {s : Finset I} {a : I → ℝ} {t : ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (ht : 0 ≤ t) (h : t ≤ ∑ i ∈ s, a i) :
    ∃ r : I → ℝ, (∀ i ∈ s, 0 ≤ r i) ∧ (∀ i ∈ s, r i ≤ a i) ∧ (∑ i ∈ s, r i) = t := by
  rcases ht.eq_or_lt with ht | ht
  · exact ⟨fun _ => 0, fun _ _ => le_rfl, ha, by simp [← ht]⟩
  have hs := ht.trans_le h
  refine ⟨fun i => (t / (∑ j ∈ s, a j)) * a i, fun i hi =>
    mul_nonneg (div_nonneg ht.le hs.le) (ha i hi), fun i hi =>
      mul_le_of_le_one_left (ha i hi) ((div_le_one hs).mpr h), ?_⟩
  rw [← mul_sum, div_mul_cancel₀ _ hs.ne']

omit [DecidableEq I] in
/-- Scale the red mean to b, and then only thin blue successes to bring
the total mean down to one when necessary. -/
private theorem thin {s : Finset I} {p a : I → ℝ} {b z g : ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hap : ∀ i ∈ s, a i ≤ p i)
    (hb : 0 ≤ b) (hb' : b ≤ z) (hz : z ≤ 1) (hg : 0 ≤ g)
    (h₀ : b ≤ ∑ i ∈ s, a i)
    (h₁ : z ≤ ∑ i ∈ s, p i)
    (h₂ : (∑ i ∈ s, p i) ≤ 1+g) :
    ∃ r q : I → ℝ, (∀ i ∈ s, 0 ≤ r i) ∧ (∀ i ∈ s, r i ≤ a i) ∧
      (∀ i ∈ s, r i ≤ q i) ∧ (∀ i ∈ s, q i ≤ p i) ∧ (∑ i ∈ s, r i) = b ∧
      z ≤ (∑ i ∈ s, q i) ∧ (∑ i ∈ s, q i) ≤ 1 ∧
      (∑ i ∈ s, p i)-(∑ i ∈ s, q i) ≤ g := by
  obtain ⟨r,hr,hra,hrb⟩ := choose_color ha hb h₀
  have hrp : ∀ i ∈ s, r i ≤ p i := fun i hi => (hra i hi).trans (hap i hi)
  rcases le_total (∑ i ∈ s, p i) 1 with h | h
  · exact ⟨r,p,hr,hra,hrp,fun _ _ => le_rfl,hrb,h₁,h,by simpa using hg⟩
  obtain ⟨u,hu,hup,hut⟩ := choose_color (a := fun i => p i-r i)
    (fun i hi => sub_nonneg.mpr (hrp i hi)) (sub_nonneg.mpr (hb'.trans hz))
    (by rw [sum_sub_distrib, hrb]; linarith)
  have hq : (∑ i ∈ s, (r i + u i)) = 1 := by rw [sum_add_distrib,hrb,hut]; ring
  exact ⟨r,fun i => r i+u i,hr,hra,fun i hi => le_add_of_nonneg_right (hu i hi),
    fun i hi => by linarith only [hup i hi],hrb,by rw [hq]; exact hz,hq.le,by rw [hq]; linarith⟩

/-- Convert the eigenvalue coin data into the estimates used by the flow.
The forced eigenvector has squared mass w on the lighter side, and a i is
the product of eigenvalue p i and the squared mass of eigenvector i on it.
Only the inequality for the two-row minors and the bounds on these means
are needed. -/
theorem coinEstimate_of_spectrum {s : Finset I} {p a : I → ℝ}
    {d mass g w conn miss : ℝ}
    (hd : 0 ≤ d) (hz : d+g ≤ 1)
    (hg : 0 ≤ g) (hg' : g ≤ 0.02)
    (hw : 0 ≤ w) (hw' : w ≤ 1/2)
    (hc : 0.99 ≤ conn) (hm : d ≤ miss)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hap : ∀ i ∈ s, a i ≤ p i)
    (hp : ∀ i ∈ s, p i ≤ 1)
    (hside : d+g ≤ w+(∑ i ∈ s, a i))
    (hlo : d+g ≤ ∑ i ∈ s, p i)
    (hhi : (∑ i ∈ s, p i) ≤ 1+g)
    (hpairs : conn*miss*(w*sole s p p+(1-2*w)*sole s p a) ≤ mass) :
    Nonempty (CoinEstimate d mass) := by
  let u := min w (d+g)
  have hu : 0 ≤ u := le_min hw (add_nonneg hd hg)
  have huw : u ≤ w := min_le_left .. 
  have huz : u ≤ d+g := min_le_right ..
  have hrlo : d+g-u ≤ ∑ i ∈ s, a i := by
    unfold u
    rcases le_total w (d+g) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h,sub_self]; exact sum_nonneg ha
  obtain ⟨r,q,hr,hra,hrq,hqp,hrb,hqz,hq,hdiff⟩ := thin ha hap
    (sub_nonneg.mpr huz) (sub_le_self _ hu) hz hg hrlo hlo hhi
  have hq₀ : ∀ i ∈ s, 0 ≤ q i := fun i hi => (hr i hi).trans (hrq i hi)
  have hq₁ : ∀ i ∈ s, q i ∈ Set.Icc (0:ℝ) 1 :=
    fun i hi => ⟨hq₀ i hi, (hqp i hi).trans (hp i hi)⟩
  have hH : sole s q q - g ≤ sole s p p := by
    linarith only [undo_thinning hp hq₀ hqp hq₀ hqp hdiff,
      mul_le_mul_of_nonneg_left hq hg]
  have hR := undo_thinning hp hq₀ hqp hr hra hdiff
  rw [hrb] at hR
  have hR₁ := sole_red_moment hq₁ hr hq
  rw [hrb] at hR₁
  have hR₂ := sole_red_cond hq₁ hr hrq hq
  dsimp only at hR₂
  rw [hrb] at hR₂
  refine ⟨⟨g,u,∑ i ∈ s, q i,sole s q q,sole s q r,conn,miss,g,g*(d+g-u),
    hg,hg',hu,huw.trans hw',huz,hqz,hq,(sole_law hq₁ hq).2.2,hR₁,hR₂,
    le_rfl,le_rfl,hc,hm,?_⟩⟩
  refine le_trans (mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (show 0 ≤ conn by linarith) (hd.trans hm))) hpairs
  have h₀ : 0 ≤ 1-2*w := by linarith
  rcases le_total w (d+g) with he | he
  · have he' : u = w := min_eq_left he
    rw [he'] at hR ⊢
    exact add_le_add (mul_le_mul_of_nonneg_left hH hw) (mul_le_mul_of_nonneg_left hR h₀)
  · have he' : u = d+g := min_eq_right he
    rw [he',sub_self] at hrb
    have hzero : sole s q r = 0 := by
      refine sum_eq_zero fun i hi => ?_
      have hz₀ := le_antisymm ((single_le_sum hr hi).trans_eq hrb) (hr i hi)
      rw [hz₀, zero_mul]
    have hp₀ := sole_nonneg hp (fun i hi => (ha i hi).trans (hap i hi))
    have ha₀ := sole_nonneg hp ha
    rw [he',hzero,sub_self,mul_zero,sub_zero,mul_zero,add_zero]
    exact le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_left hH (add_nonneg hd hg) |>.trans
        (mul_le_mul_of_nonneg_right he hp₀)) (mul_nonneg h₀ ha₀)

end Coins
end RecursiveTSP.Exterior
