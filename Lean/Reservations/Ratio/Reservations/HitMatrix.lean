import Reservations.Miss

/-!
# The stochastic miss reduction

The conditional triple and four-exit inequalities are expressed without
division by a layer probability. A zero-probability layer therefore
contributes nothing. The final comparison sums one matrix estimate per
child with its own conditional mean.
-/

noncomputable section
namespace Reservations.Exterior.Single
open Finset
open scoped Classical
set_option maxHeartbeats 900000

variable {I Ω K : Type} [Fintype Ω] [Fintype K]

def three (M a : ℝ) := 3 - max 0 (min M 1.75 - a)
def four (M : ℝ) := 4 - max 0 (min M 2.60 - 2)
def unspent (M a : ℝ) := max 0 (min M 2 - 1 - a)
def price4 (M a : ℝ) := (four M-unspent M a)^2/(16*four M)
def d3 (R M a : ℝ) := R/2+(1-3*R)*three M a/18
def d4 (c M a : ℝ) := c+(1-4*c)*price4 M a
def charge (r R c M a : ℝ) (n : ℕ) :=
  if n = 3 then d3 R M a else if n = 4 then d4 c M a else pairCharge r n

theorem three_formula (R M a : ℝ) :
    d3 R M a = 1/6 - (1-3*R)/18 * max 0 (min M 1.75 - a) := by
  unfold d3 three
  ring

/-- The triple bound when the conditional count has three Bernoulli
    parameters. Zero parameters provide the necessary padding. -/
theorem triple_moment {x y z v : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hv : x+y+z ≤ v) :
    x*y*z ≤ v/18 * (2*(x*y+y*z+z*x)) := by
  have h := mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ x*y+y*z+z*x)
  linarith only [h,mul_nonneg hx (sq_nonneg (y-z)),
    mul_nonneg hy (sq_nonneg (z-x)),mul_nonneg hz (sq_nonneg (x-y))]

/-- Two unordered pairs in different children. The two payments
    cover one unit by a two-variable Cauchy inequality. -/
theorem double_pairs {D u v x y : ℝ} (hd : 0 < D) (hx : 0 < x) (hy : 0 < y)
    (h : x + y ≤ D-u-v) :
    1 ≤ (D-u)^2/(4*D*y) + (D-v)^2/(4*D*x) := by
  have h1 : 4*D*(x+y) ≤ (2*D-u-v)^2 := by
    linarith only [mul_le_mul_of_nonneg_left h hd.le,sq_nonneg (u+v)]
  have h2 : (2*D-u-v)^2*x*y ≤ ((D-u)^2*x+(D-v)^2*y)*(x+y) := by
    linarith only [sq_nonneg ((D-u)*x-(D-v)*y)]
  have h3 : 4*D*x*y ≤ (D-u)^2*x+(D-v)^2*y := by
    apply le_of_mul_le_mul_right _ (add_pos hx hy)
    linarith only [h2,mul_le_mul_of_nonneg_right h1 (mul_pos hx hy).le]
  field_simp
  linarith only [h3]

theorem four_same {D u x : ℝ} (hd : 0 < D) (hx : 0 < x)
    (h : x ≤ D-u) (hu : 3*u ≤ D) :
    1 ≤ 12*((D-u)^2/(8*D))/x := by
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h hd.le,
    mul_nonneg (sub_nonneg.mpr hu) (show 0 ≤ D-u by linarith)]

theorem two_trials {x y a v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hv : x+y ≤ v) (hp : 0 < v) (ha : 0 ≤ a) :
    (2*a/v)*(x*y) ≤ a*(x+y)/2 := by
  have h : 4*x*y ≤ v*(x+y) := by
    linarith only [sq_nonneg (x-y),mul_le_mul_of_nonneg_right hv (add_nonneg hx hy)]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h ha]

def occ (n : ℕ) : ℝ := if 0 < n then 1 else 0
def tripleError (N : I → ℕ) (M : ℝ) (a : I → ℝ) (i : I) (n : ℕ) :=
  if n = 3 then triples N i - (three M (a i))/18 * (ordered (N i):ℝ) else 0
def fourError (S : Finset I) (N : I → ℕ) (M : ℝ) (a : I → ℝ) (n : ℕ) :=
  if n = 4 then (if (singles S N).card = 0 then (1:ℝ) else 0) -
    ∑ i ∈ S, price4 M (a i) * (ordered (N i):ℝ) else 0

def raw (N : I → ℕ) (r a : I → ℝ) (R c M : ℝ) (i : I) (n : ℕ) :=
  (N i:ℝ)*lengthCharge (r i) n + (ordered (N i):ℝ)*charge (r i) R c M (a i) n

/-- Subtract the two exceptional-layer errors before averaging. -/
theorem miss_point (S : Finset I) (N : I → ℕ) (r a : I → ℝ)
    {R c : ℝ} (hr : ∀ i ∈ S, 0 ≤ r i ∧ r i ≤ R) (h0 : 0 ≤ R) (hu : R ≤ 0.275)
    (hc : 0 ≤ c) (h1 : R ≤ 6*c) (h2 : R^2 ≤ 2*c)
    (M : ℝ) {n : ℕ} (hn : (∑ i ∈ S, N i) = n) :
    occ n - hit S N r ≤ (∑ i ∈ S, raw N r a R c M i n) +
      (1-3*R) * (∑ i ∈ S, tripleError N M a i n) + (1-4*c)*fourError S N M a n := by
  by_cases h : n = 0
  · rw [h] at hn ⊢
    have hz (i) (hi : i ∈ S) : N i = 0 := by
      have hle : N i ≤ ∑ j ∈ S, N j := single_le_sum (fun _ _ => Nat.zero_le _) hi
      omega
    have hh : ∑ i ∈ S, raw N r a R c M i 0 = 0 := sum_eq_zero fun i hi => by
      simp [raw,hz i hi,ordered]
    have hl : 0 ≤ hit S N r := hit_nonneg S N r (fun i hi =>
      ⟨(hr i hi).1,(hr i hi).2.trans (by linarith)⟩)
    simp only [hh,tripleError,fourError,occ]
    norm_num
    exact hl
  have hp : 0 < n := Nat.pos_of_ne_zero h
  rw [occ,ite_eq_left hp]
  by_cases h3 : n = 3
  · rw [h3]
    have hh := three_miss S N r hr h0 hu (hn.trans h3)
    refine hh.trans_eq ?_
    have ht : fourError S N M a 3 = 0 := by norm_num [fourError]
    rw [ht,mul_zero,add_zero,Nat.cast_sum,mul_sum,mul_sum,mul_sum,
      ← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [raw,charge,ite_true,d3,tripleError]
    ring
  by_cases h4 : n = 4
  · rw [h4]
    have hh := four_miss S N r hr hc h1 h2 (hn.trans h4)
    refine hh.trans_eq ?_
    have ht : (∑ i ∈ S, tripleError N M a i 4) = 0 := by norm_num [tripleError]
    rw [ht,mul_zero,add_zero,fourError,ite_eq_left rfl,mul_sub,← add_sub_assoc,eq_sub_iff_add_eq]
    rw [add_right_comm,add_left_inj,Nat.cast_sum,mul_sum,mul_sum,
      ← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    norm_num [raw,charge,d4]
    ring
  simpa only [raw,charge,tripleError,fourError,ite_eq_right h3,ite_eq_right h4,sum_const_zero,
    mul_zero,add_zero] using regular_miss S N r
    (fun i hi => ⟨(hr i hi).1,(hr i hi).2.trans hu⟩) hn hp h3 h4

theorem miss_mean (q : Law Ω) (S : Finset I) (N : Ω → I → ℕ) (n : Ω → ℕ)
    (hn : ∀ w, (∑ i ∈ S, N w i) = n w) (r a : I → ℝ)
    {R c : ℝ} (hr : ∀ i ∈ S, 0 ≤ r i ∧ r i ≤ R) (h0 : 0 ≤ R) (hu : R ≤ 0.275)
    (hc : 0 ≤ c) (h1 : R ≤ 6*c) (h2 : R^2 ≤ 2*c) (h4 : 4*c ≤ 1)
    (M : ℝ)
    (triple : ∀ i ∈ S, q.avg (fun w => tripleError (N w) M a i (n w)) ≤ 0)
    (quad : q.avg (fun w => fourError S (N w) M a (n w)) ≤ 0) :
    q.avg (fun w => occ (n w)) - q.avg (fun w => hit S (N w) r) ≤
      ∑ i ∈ S, q.avg (fun w => raw (N w) r a R c M i (n w)) := by
  let f := fun i w => raw (N w) r a R c M i (n w)
  let g := fun i w => tripleError (N w) M a i (n w)
  let v := fun w => fourError S (N w) M a (n w)
  have h := q.avg_mono fun w => miss_point S (N w) r a hr h0 hu hc h1 h2 M (hn w)
  rw [q.avg_sub (fun w => occ (n w)) (fun w => hit S (N w) r),
    q.avg_add (fun w => (∑ i ∈ S, f i w)+(1-3*R)*(∑ i ∈ S, g i w)) (fun w => (1-4*c)*v w),
    q.avg_add (fun w => ∑ i ∈ S, f i w) (fun w => (1-3*R)*(∑ i ∈ S, g i w)),
    q.avg_smul _ v,q.avg_smul _ (fun w => ∑ i ∈ S, g i w),q.avg_sum S f,q.avg_sum S g] at h
  have ht : ∑ i ∈ S, q.avg (g i) ≤ 0 := sum_nonpos triple
  exact h.trans ((add_le_of_nonpos_right
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h4) quad)).trans
      (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (by linarith only [hu]) ht)))

/-- L carries expected first charges, D the expected second charges
    with zero diagonal, after deleting the distinguished trials. -/
def block (b : ℝ) (h L : K → ℝ) (D : K → K → ℝ) :=
  ∑ j, ∑ k, h j*h k * (b*D j k + (L j + L k)/2)

theorem block_eq (b : ℝ) (h L : K → ℝ) (D : K → K → ℝ) (hs : ∑ i, h i = 1) :
    block b h L D = (∑ i, h i * L i) + b * (∑ j, ∑ k, h j*h k * D j k) := by
  let f := fun j k => h j * L j * h k
  have hf : (∑ j, ∑ k, f j k) = ∑ j, h j * L j := by
    apply sum_congr rfl
    intro j _
    unfold f
    rw [← mul_sum,hs,mul_one]
  have hg : (∑ j, ∑ k, f k j) = ∑ j, h j * L j := sum_comm.trans hf
  have he : block b h L D =
      b * (∑ j, ∑ k, h j*h k * D j k) + ((∑ j, ∑ k, f j k)+(∑ j, ∑ k, f k j))/2 := by
    simp only [block,mul_sum,← sum_add_distrib,sum_div]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    unfold f
    ring
  rw [he,hf,hg]
  ring

theorem matrix_majorant {x b u v : ℝ} (hx : 0 ≤ x) (hb : x ≤ b) (h L : K → ℝ)
    (D : K → K → ℝ) (hs : ∑ i, h i = 1) (hn : ∀ i, 0 ≤ h i)
    (hd : ∀ i j, 0 ≤ D i j)
    (first : u ≤ x * (∑ i, h i*L i))
    (second : v ≤ x^2 * (∑ j, ∑ k, h j*h k*D j k)) :
    u+v ≤ x * block b h L D := by
  have hp : 0 ≤ ∑ j, ∑ k, h j*h k*D j k :=
    sum_nonneg fun j _ => sum_nonneg fun k _ => mul_nonneg (mul_nonneg (hn j) (hn k)) (hd j k)
  rw [block_eq b h L D hs]
  linarith only [first,second,mul_nonneg (mul_nonneg hx (sub_nonneg.mpr hb)) hp]

/-- Averaging the individual matrix tests at the conditional masses
    leaves a single copy of the union probability. -/
theorem average_matrix (S : Finset I) (m H B : I → ℝ) (p found survive : ℝ)
    (hp : 0 ≤ p) (hm : ∀ i ∈ S, 0 ≤ m i) (hM : 0 < ∑ i ∈ S, m i)
    (miss : found - survive ≤ ∑ i ∈ S, m i*B i)
    (matrix : ∀ i ∈ S, p*found - (∑ j ∈ S, m j)*H i -
      p*(∑ j ∈ S, m j)*B i ≥ 0) :
    ∑ i ∈ S, m i*H i ≤ p*survive := by
  let M := ∑ i ∈ S, m i
  have h : 0 ≤ ∑ i ∈ S, (p*found*m i - M*(m i*H i) - p*M*(m i*B i)) := by
    refine sum_nonneg fun i hi => ?_
    unfold M
    linarith only [mul_nonneg (hm i hi) (matrix i hi)]
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum] at h
  apply le_of_mul_le_mul_left _ hM
  unfold M at h
  linarith only [h,mul_le_mul_of_nonneg_left miss (mul_nonneg hp hM.le)]

/-- After comparing coefficients of the first and second derivatives,
    the off-diagonal minors can only decrease the pair payment. -/
theorem gram_drop {x : ℝ} (h : K → ℝ) (A D : K → K → ℝ)
    (hd : ∀ i j, 0 ≤ D i j) :
    (∑ i, ∑ j, (x^2*h i*h j - A i j^2)*D i j) ≤
      x^2 * ∑ i, ∑ j, h i*h j*D i j := by
  simp only [mul_sum]
  exact sum_le_sum (fun i _ => sum_le_sum (fun j _ => by
    linarith only [mul_nonneg (sq_nonneg (A i j)) (hd i j)]))

/-- The endpoint inequality reduces to the two exceptional layers,
    the derivative coefficient formulas, and one quadratic form per
    child. The same random outcome determines all the child counts. -/
theorem endpoint_hit (q : Law Ω) (S : Finset I) (N : Ω → I → ℕ) (n : Ω → ℕ)
    (hn : ∀ w, (∑ i ∈ S, N w i) = n w) (r a b m H : I → ℝ)
    {R c : ℝ} (hr : ∀ i ∈ S, 0 ≤ r i ∧ r i ≤ R) (h0 : 0 ≤ R) (hu : R ≤ 0.275)
    (hc : 0 ≤ c) (h1 : R ≤ 6*c) (h2 : R^2 ≤ 2*c) (h4 : 4*c ≤ 1)
    (p : ℝ) (hp : 0 ≤ p) (hm : ∀ i ∈ S, 0 ≤ m i)
    (hb : ∀ i ∈ S, m i ≤ b i) (h L : I → K → ℝ) (A D : I → K → K → ℝ)
    (hs : ∀ i ∈ S, ∑ j, h i j = 1) (hw : ∀ i ∈ S, ∀ j, 0 ≤ h i j)
    (hd : ∀ i ∈ S, ∀ j k, 0 ≤ D i j k) :
    let M := ∑ i ∈ S, m i
    (∀ i ∈ S, q.avg (fun w => tripleError (N w) M a i (n w)) ≤ 0) →
    q.avg (fun w => fourError S (N w) M a (n w)) ≤ 0 →
    (∀ i ∈ S, q.avg (fun w => (N w i:ℝ)*lengthCharge (r i) (n w)) =
      m i * ∑ j, h i j * L i j) →
    (∀ i ∈ S, q.avg (fun w => (ordered (N w i):ℝ)*charge (r i) R c M (a i) (n w)) =
      ∑ j, ∑ k, (m i^2*h i j*h i k - A i j k^2)*D i j k) →
    (∀ i ∈ S, 0 ≤ p*q.avg (fun w => occ (n w))-M*H i-p*M*block (b i) (h i) (L i) (D i)) →
    (∑ i ∈ S, m i*H i) ≤ p*q.avg (fun w => hit S (N w) r) := by
  intro M triple quad first second matrix
  have hM : 0 ≤ M := sum_nonneg hm
  rcases hM.eq_or_lt with hz|hpos
  · rw [sum_eq_zero (fun i hi => by
      have hmi : m i ≤ M := single_le_sum hm hi
      rw [show m i = 0 from le_antisymm (hmi.trans hz.ge) (hm i hi),zero_mul])]
    exact mul_nonneg hp (sum_nonneg fun w _ => mul_nonneg (q.nonneg _)
      (hit_nonneg S (N w) r (fun i hi => ⟨(hr i hi).1,(hr i hi).2.trans (by linarith)⟩)))
  refine average_matrix S m H (fun i => block (b i) (h i) (L i) (D i)) p _ _ hp hm hpos ?_ matrix
  refine (miss_mean q S N n hn r a hr h0 hu hc h1 h2 h4 M triple quad).trans ?_
  refine sum_le_sum fun i hi => ?_
  unfold raw
  rw [q.avg_add (fun w => (N w i:ℝ)*lengthCharge (r i) (n w))
    (fun w => (ordered (N w i):ℝ)*charge (r i) R c M (a i) (n w))]
  exact matrix_majorant (hm i hi) (hb i hi) (h i) (L i) (D i) (hs i hi) (hw i hi)
    (hd i hi) (first i hi).le ((second i hi).le.trans (gram_drop _ _ _ (hd i hi)))

end Reservations.Exterior.Single
