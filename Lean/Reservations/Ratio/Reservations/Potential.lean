import Reservations.Lottery

/-!
# Seven-position potential

The heights are right endpoints of successive intervals of constant
eligibility. Their nonnegative lengths are recorded in cost units.
A trial is assigned to each strict ancestor. The tail probability is
evaluated after counting actual earlier substitutions.
-/
noncomputable section
namespace Reservations.Exterior.Exchange
open Finset TSPGap RecursiveTSP.Pricing
open scoped Classical
set_option maxHeartbeats 1400000
variable {n : ℕ} {G : Edges n} {W : Finset (Label n)} {c x : Vec n}
    {D R : Finset (Shore n)} {C : Shore n → Finset (Shore n)}
    {P Q U : Shore n}

structure Potential (n : ℕ) where
  A : Shore n → Shore n → ℝ
  B : Shore n → Shore n → ℝ
  rate : Shore n → Shore n → Shore n → ℝ
  prob : ∀ Q U P, 0 ≤ rate Q U P ∧ rate Q U P ≤ 1
  ancestor : ∀ Q U P, ¬ Q ⊂ P → rate Q U P = 0
  heights : Shore n → Finset ℝ
  width : Shore n → ℝ → ℝ
  positive : ∀ Q, ∀ t ∈ heights Q, 0 < t
  nonneg : ∀ Q t, 0 ≤ width Q t

namespace Potential
variable (v : Potential n)

def threshold (Q U : Shore n) (t : ℝ) :=
  if t ≤ v.A Q U then if t ≤ v.B Q U then 2 else 1 else (0 : ℕ)

def factor (R : Finset (Shore n)) (M : Edges n) (Q U : Shore n) (t : ℝ) :=
  Trial.tail R (v.rate Q U) (v.threshold Q U t - count M (outer Q U))

def layer (C : Shore n → Finset (Shore n)) (R : Finset (Shore n))
    (M : Edges n) (Q : Shore n) (t : ℝ) :=
  v.width Q t * (1 - ∏ U ∈ C Q, v.factor R M Q U t)

def regional (C : Shore n → Finset (Shore n)) (R : Finset (Shore n))
    (M : Edges n) (Q : Shore n) :=
  ∑ t ∈ v.heights Q, v.layer C R M Q t

def total (C : Shore n → Finset (Shore n)) (R : Finset (Shore n)) (M : Edges n) :=
  ∑ Q ∈ R, v.regional C R M Q

def value (Q U : Shore n) (M : Edges n) :=
  let N := count M (outer Q U)
  if N = 0 then v.A Q U else if N = 1 then v.B Q U else 0

def measured (Q : Shore n) (y : ℝ) :=
  (∑ t ∈ v.heights Q, if t ≤ y then v.width Q t else 0) ≤ y

theorem threshold_le (Q U : Shore n) (t : ℝ) : v.threshold Q U t ≤ 2 := by
  unfold threshold
  split_ifs <;> decide

theorem current_bound (P : Shore n) (M : Edges n)
    (hmax : ∀ Q ∈ R, Q.card ≤ P.card) (y : ℝ) (size : v.measured P y)
    (covers : ∀ U ∈ C P, v.value P U M ≤ y) :
    v.regional C R M P ≤ y := by
  refine le_trans (sum_le_sum fun t ht => ?_) size
  have hz (U) (Q) (hq : Q ∈ R) : v.rate P U Q = 0 :=
    v.ancestor P U Q (fun hs => (not_lt_of_ge (hmax Q hq)) (card_lt_card hs))
  unfold layer
  by_cases h : t ≤ y
  · rw [ite_eq_left h]
    have hh : 0 ≤ ∏ U ∈ C P, v.factor R M P U t := by
      refine prod_nonneg fun U _ => Trial.nonneg (v.prob P U) ?_
      exact le_trans (Nat.sub_le ..) (v.threshold_le P U t)
    exact mul_le_of_le_one_right (v.nonneg P t) (by linarith)
  · have ones (U) (hu : U ∈ C P) : v.factor R M P U t = 1 := by
      have hval := covers U hu
      have hlt := v.positive P t ht
      have bound : v.threshold P U t ≤ count M (outer P U) := by
        by_cases ha : t ≤ v.A P U
        · have hn : count M (outer P U) ≠ 0 := by
            intro h0
            simp [value,h0] at hval
            exact h (ha.trans hval)
          by_cases hb : t ≤ v.B P U
          · have hn' : count M (outer P U) ≠ 1 := by
              intro h1
              simp [value,h1] at hval
              exact h (hb.trans hval)
            simp [threshold,ha,hb]; omega
          · simp [threshold,ha,hb]; omega
        · simp [threshold,ha]
      rw [factor,Trial.zero (hz U),Nat.sub_eq_zero_of_le bound,ite_eq_left rfl]
    rw [prod_eq_one ones,sub_self,mul_zero,ite_eq_right h]

/-- A single edge can increment the counter of at most one child. -/
theorem exclusive {U V Q : Shore n} (hu : U ⊆ Q) (hv : V ⊆ Q) (dis : Disjoint U V)
    {F : Edges n} (small : F.card ≤ 1) :
    count F (outer Q U) = 0 ∨ count F (outer Q V) = 0 := by
  rcases Nat.eq_zero_or_pos F.card with h|h
  · rw [Multiset.card_eq_zero.mp h]; left; rfl
  obtain ⟨e,rfl⟩ := Multiset.card_eq_one.mp (show F.card = 1 by omega)
  by_cases he : e ∈ outer Q U
  · right
    refine count_zero fun f hf hv' => ?_
    obtain rfl := Multiset.mem_singleton.mp hf
    induction f using Sym2.ind with
    | _ a b =>
      rw [outer,mem_betweenEdges_pair] at he hv'
      simp only [mem_compl] at he hv'
      rcases he with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rcases hv' with ⟨ha',hb'⟩|⟨ha',hb'⟩
      · exact disjoint_left.mp dis ha ha'
      · exact hb' (hu ha)
      · exact hb (hv ha')
      · exact disjoint_left.mp dis ha ha'
  · exact .inl (count_zero fun f hf => (Multiset.mem_singleton.mp hf).symm ▸ he)

variable {Ω : Type} [Fintype Ω]

theorem layer_mean (sites : Sites G W D C)
    (dis : ∀ Q ∈ D, ∀ U ∈ C Q, ∀ V ∈ C Q, U ≠ V → Disjoint U V)
    (q : Law Ω) (new : Ω → Edges n) (small : ∀ w, (new w).card ≤ 1)
    (hp : P ∈ R) (hq : Q ∈ D)
    (risk : ∀ U ∈ C Q, q.avg (fun w => (count (new w) (outer Q U) : ℝ)) ≤ v.rate Q U P)
    (M : Edges n) (t : ℝ) :
    v.layer C R M Q t ≤ q.avg (fun w => v.layer C (R.erase P) (M + new w) Q t) := by
  let I := ↥(C Q)
  let a (i : I) := v.factor (R.erase P) M Q i.val t
  let b (i : I) (w : Ω) := v.factor (R.erase P) (M + new w) Q i.val t
  let f (i : I) := v.factor R M Q i.val t
  let k (i : I) := v.threshold Q i.val t - count M (outer Q i.val)
  let inc (i : I) (w : Ω) := count (new w) (outer Q i.val)
  have hinc (i) (w) : inc i w ≤ 1 :=
    le_trans (Multiset.card_le_card (Multiset.filter_le _ _)) (small w)
  have hk (i : I) : k i ≤ 2 := le_trans (Nat.sub_le ..) (v.threshold_le Q i.val t)
  have hb (i) (w) :
      b i w = Trial.tail (R.erase P) (v.rate Q i.val) (k i - inc i w) := by
    unfold b factor k inc
    rw [count_add,Nat.sub_sub]
  have pos (i) : 0 ≤ a i := Trial.nonneg (v.prob Q i.val) (hk i)
  have le (i) (w) : a i ≤ b i w := by
    rw [hb]
    rcases show inc i w = 0 ∨ inc i w = 1 by have := hinc i w; omega with h|h
    · rw [h,Nat.sub_zero]; exact le_rfl
    · rw [h]; exact Trial.mono (v.prob Q i.val) (hk i)
  have exc (i j : I) (ne : i ≠ j) (w) : b i w = a i ∨ b j w = a j := by
    have hx := exclusive (sites.child Q hq i.val i.property)
      (sites.child Q hq j.val j.property)
      (dis Q hq i.val i.property j.val j.property (fun e => ne (Subtype.ext e))) (small w)
    change inc i w = 0 ∨ inc j w = 0 at hx
    rw [hb,hb]
    rcases hx with hx|hx
    · left; rw [hx,Nat.sub_zero]; rfl
    · right; rw [hx,Nat.sub_zero]; rfl
  have pay (i : I) : q.avg (b i) ≤ f i := by
    rw [funext (hb i)]
    exact Trial.average q (v.prob Q i.val) hp (hk i) (inc i) (hinc i) (risk i.val i.property)
  have pp := q.avg_exclusive_product univ a b pos le exc
  have hpos (i) (_ : i ∈ (univ : Finset I)) : 0 ≤ q.avg (b i) := by
    rw [← q.avg_const 0]
    exact q.avg_mono fun w => (pos i).trans (le i w)
  have hp' : q.avg (fun w => ∏ i, b i w) ≤ ∏ i, f i :=
    pp.trans (prod_le_prod₀ hpos (fun i _ => pay i))
  have eq (S : Finset (Shore n)) (N : Edges n) :
      v.layer C S N Q t =
        v.width Q t * (1 - ∏ i : I, v.factor S N Q i.val t) := by
    unfold layer I
    rw [prod_coe_sort (C Q) (fun i => v.factor S N Q i t)]
  simp_rw [eq]
  rw [q.avg_smul _ (fun w => 1 - ∏ i : I, b i w),
    q.avg_sub (fun _ => 1) (fun w => ∏ i : I, b i w),q.avg_const]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left hp' _) (v.nonneg _ _)

end Potential
end Reservations.Exterior.Exchange
