import Reservations.MandatoryGraph
import Reservations.Collision

/-!
# An additive singleton price valid at arbitrary multiplicity

The sublist is nonempty with probability at least 0.978 times its mean
divided by the whole cut mean. Subtract the probability of a repeated
child by the union bound. No conditional matrix tests are needed.
-/
noncomputable section
namespace Reservations.Exterior.Single
open Finset Real TSPGap TSPGap.Bernoulli Trials Exchange Trees
open Reservations.Exterior.Trees.Count Trees.Conditioned
open scoped Classical
set_option maxHeartbeats 1400000
variable {Ω I : Type} [Fintype Ω]

def repeated (n : ℕ) : ℝ := if 2 ≤ n then 1 else 0

def rate (b : ℝ) :=
  if b ≤ 0.60 then 0.033+0.305*b else 0.0968+0.224*b

theorem rate_bounds {b : ℝ} (h : 0 ≤ b) (h' : b ≤ 1) : 0 ≤ rate b ∧ rate b ≤ 0.321 := by
  unfold rate
  split <;> constructor <;> linarith

theorem exp_affine {b : ℝ} (h : b ≤ 1) : 0.448*(1.8-b) ≤ exp (-b) := by
  have h1 : 0.448 ≤ exp (-(0.8:ℝ)) := by
    rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _)]
    have h2 : (0.448*exp (0.8:ℝ))^5 ≤ 1^5 := by
      rw [mul_pow,← Real.exp_nat_mul]
      norm_num
      rw [show (4:ℝ) = (4:ℕ)*(1:ℝ) by norm_num,exp_nat_mul]
      linarith only [pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 4]
    exact le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) (by norm_num) h2
  have h2 : 1.8-b ≤ exp (0.8-b) := by linarith only [add_one_le_exp (0.8-b)]
  have h3 := mul_le_mul h1 h2 (by linarith) (exp_pos _).le
  rwa [← exp_add,show -(0.8:ℝ)+(0.8-b) = -b by ring] at h3

theorem repeat_cost (q : Law Ω) (N : Ω → ℕ) (ht : IndependentSum q N)
    {m b : ℝ} (hm : q.avg (fun w => (N w:ℝ)) = m) (hb : m ≤ b) (hb' : b ≤ 1) :
    q.avg (fun w => repeated (N w)) ≤ m*rate b := by
  have hm0 : 0 ≤ m := by
    rw [← hm]
    exact sum_nonneg fun w _ => mul_nonneg (q.nonneg _) (Nat.cast_nonneg _)
  unfold rate
  split
  · rename_i h
    obtain ⟨J,_,a,ha,he⟩ := ht
    have hs : ∑ i, a i = m := by rw [← trials_mean,← he,gen_mean,hm]
    have hh := zero_one a ha hs (hb.trans h)
    unfold trials at he
    rw [probCount_eq_coeff,probCount_eq_coeff,← he,coefficient,coefficient] at hh
    have h1 (w) : repeated (N w) = 1 - (empty (N w) + yes (N w)) := by
      unfold repeated empty yes
      split <;> split <;> split <;> first | norm_num | omega
      all_goals omega
    rw [funext h1,q.avg_sub (fun _ => 1) (fun w => empty (N w)+yes (N w)),q.avg_const,
      q.avg_add (fun w => empty (N w)) (fun w => yes (N w))]
    unfold empty yes
    linarith only [hh,mul_le_mul_of_nonneg_left hb hm0]
  · have h1 : m*(0.448*(1.8-b)) ≤ q.avg (fun w => yes (N w)) := by
      have h := (exp_affine hb').trans (exp_le_exp.mpr (neg_le_neg hb))
      exact le_trans (mul_le_mul_of_nonneg_left h hm0) ((ht.lower hm).2 (by linarith))
    have h2 (w) : 2*repeated (N w) + yes (N w) ≤ (N w:ℝ) := by
      by_cases he : N w = 1
      · norm_num [yes,repeated,he]
      unfold repeated
      split
      · rename_i hn
        simp only [yes,he,ite_false,add_zero,mul_one]
        exact_mod_cast hn
      simp [yes,he]
    have h3 := q.avg_mono h2
    rw [q.avg_add (fun w => 2*repeated (N w)) (fun w => yes (N w)),
      q.avg_smul _ (fun w => repeated (N w)),hm] at h3
    linarith only [h1,h3]

theorem union_point (S : Finset I) (N : I → ℕ) :
    1 - empty (∑ i ∈ S, N i) - ∑ i ∈ S, repeated (N i) ≤ hit S N (fun _ => 0) := by
  have h0 : 0 ≤ ∑ i ∈ S, repeated (N i) := sum_nonneg fun _ _ =>
    by unfold repeated; split <;> simp
  have h1 : 0 ≤ hit S N (fun _ => 0) := hit_nonneg _ _ _ fun _ _ => ⟨le_rfl,zero_le_one⟩
  by_cases h : (∑ i ∈ S, N i) = 0
  · rw [empty,ite_eq_left h]; linarith
  rw [empty,ite_eq_right h]
  obtain ⟨i,hi,hpos⟩ := exists_ne_zero_of_sum_ne_zero h
  by_cases hh : N i = 1
  · have hz : (∏ _ ∈ S.filter (fun i => N i = 1), (0:ℝ)) = 0 :=
      prod_eq_zero (mem_filter.mpr ⟨hi,hh⟩) rfl
    rw [hit,hz]; linarith
  · have hb := single_le_sum (f := fun j => repeated (N j))
        (fun _ _ => by unfold repeated; split <;> simp) hi
    rw [repeated,ite_eq_left (by omega : 2 ≤ N i)] at hb
    linarith

variable {n : ℕ} {x : Vec (n+1)} {P : Shore n}

theorem additive_hit (hx : x ∈ subtourLP (n+1)) (ν : TreeDist n (internal x))
    (hν : IsMaxEntropyLimit ν) (hP : P.Nonempty) (hp : 0 < ν.probEvent (InducesTreeOn P))
    (he : excess x P < 2) (S : Finset I) (D : I → Finset (Edge (n+1)))
    (hd : ∀ i ∈ S, D i ⊆ cutEdges (P.image Fin.castSucc))
    (dis : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (D i) (D j))
    (b : I → ℝ) :
    let q := draws P hx ν hp
    let p := exitMean x ν P
    let m := fun i => q.avg (fun z => (total (D i) z:ℝ))
    (∀ i ∈ S, m i ≤ b i) → (∀ i ∈ S, b i ≤ 1) →
    (∑ i ∈ S, m i * (0.978-p*rate (b i))) ≤
      p * q.avg (fun z => hit S (fun j => total (D j) z) (fun _ => 0)) := by
  intro q p m h1 h2
  have hp0 : 0 ≤ p := (by norm_num : (0:ℝ) ≤ 2).trans (RegionList.p_bounds hx ν hν hP he).1
  have sub : S.biUnion D ⊆ cutEdges (P.image Fin.castSucc) := by
    intro e he'
    obtain ⟨j,hj,h⟩ := mem_biUnion.mp he'
    exact hd j hj h
  have ht : total (S.biUnion D) = fun z => ∑ j ∈ S, total (D j) z := by
    funext z; exact count_union _ _ D dis
  have h3 := sublist_exists hx ν hν hP hp he sub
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
  have hh : (∑ i ∈ S, m i*(0.978-p*rate (b i))) =
      0.978 * (∑ i ∈ S, m i) - p * ∑ i ∈ S, m i*rate (b i) := by
    rw [mul_sum,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [hh]
  apply le_trans _ (mul_le_mul_of_nonneg_left h4 hp0)
  rw [mul_sub p (1-_)]
  exact sub_le_sub h3 (mul_le_mul_of_nonneg_left h5 hp0)

end Reservations.Exterior.Single
