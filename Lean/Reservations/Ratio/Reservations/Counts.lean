import Reservations.SingleExit
import Reservations.MultiMean
import TSPGap.FederMihail

/-!
# Joint moments of sampled exit counts

The two root labels are independent draws and can coincide. Counts
therefore use multiset occurrences. The tree part uses negative association
for increasing events on disjoint sets of coordinates. The resulting
inequality controls a marked exit paired with any number of other exits.
-/

noncomputable section
namespace Reservations.Exterior.Trees
open Finset TSPGap
open scoped Classical
set_option maxHeartbeats 180000

variable {n : ℕ} {x : Vec (n+1)}

def hits (D : Finset (Edge (n+1))) (T : Sample n) (i j : RootLabel n) : ℝ :=
  Exchange.count (sampled T i j) D

theorem hits_cost (D : Finset (Edge (n+1))) :
    hits D = sampleCost (indicator D) := by
  funext T i j
  rw [hits, ← counted, sampled_cost]

theorem hits_mean (hx : x ∈ subtourLP (n+1)) (μ : TreeDist n (internal x))
    (D : Finset (Edge (n+1))) :
    splitMean hx (asLaw μ) (hits D) = lpCost (indicator D) x := by
  rw [hits_cost, split_mean_cost hx _ _ (asLaw_marginal μ)]

namespace Count

variable {Ω Γ : Type} [Fintype Ω] [Fintype Γ]

/-- The expectation after marking an occurrence is bounded by the
    expected number of marks times the original expectation. -/
def Marked (q : Law Ω) (A B : Ω → ℕ) : Prop :=
  ∀ f : ℕ → ℝ, Monotone f →
    q.avg (fun t => (A t : ℝ) * f (B t - 1)) ≤
      q.avg (fun t => (A t : ℝ)) * q.avg (fun t => f (B t))

def joint (p : Law Ω) (q : Law Γ) : Law (Ω × Γ) where
  mass z := p.mass z.1 * q.mass z.2
  nonneg z := mul_nonneg (p.nonneg _) (q.nonneg _)
  normalized := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum,q.normalized,mul_one,p.normalized]

theorem joint_avg (p : Law Ω) (q : Law Γ) (f : Ω × Γ → ℝ) :
    (joint p q).avg f = p.avg (fun t => q.avg (fun u => f (t,u))) := by
  simp only [Law.avg,joint,Fintype.sum_prod_type,mul_sum,mul_assoc]

theorem marked_shift {p : Law Ω} {A B : Ω → ℕ} (hp : Marked p A B)
    (f : ℕ → ℝ) (hf : Monotone f) (a : ℕ) :
    p.avg (fun t => (A t : ℝ) * f (B t + a - 1)) ≤
      p.avg (fun t => (A t : ℝ)) * p.avg (fun t => f (B t + a)) := by
  refine le_trans (p.avg_mono ?_) (hp (fun m => f (m+a)) (fun _ _ h => hf (Nat.add_le_add_right h a)))
  exact fun t => mul_le_mul_of_nonneg_left (hf (by omega)) (Nat.cast_nonneg _)

def plus (A : Ω → ℕ) (B : Γ → ℕ) (z : Ω × Γ) := A z.1 + B z.2

/-- Independent sums preserve the bound. Each root choice is handled
    separately, even when the other choice has the identical label. -/
theorem marked_joint {p : Law Ω} {q : Law Γ} {A B : Ω → ℕ} {C D : Γ → ℕ}
    (hp : Marked p A B) (hq : Marked q C D) :
    Marked (joint p q) (plus A C) (plus B D) := by
  unfold plus
  intro f hf
  let g := fun t u => f (B t + D u - 1)
  let G := fun t u => f (B t + D u)
  have l (u) : p.avg (fun t => (A t : ℝ) * g t u) ≤
      p.avg (fun t => (A t : ℝ)) * p.avg (fun t => G t u) :=
    marked_shift hp f hf (D u)
  have r (t) : q.avg (fun u => (C u : ℝ) * g t u) ≤
      q.avg (fun u => (C u : ℝ)) * q.avg (G t) := by
    simpa only [g,G,Nat.add_comm (B t)] using marked_shift hq f hf (B t)
  have hl := q.avg_mono l
  rw [q.avg_smul _ (fun u => p.avg (fun t => G t u)), ← p.avg_swap q G,
    ← p.avg_swap q (fun t u => (A t : ℝ) * g t u)] at hl
  have hr := p.avg_mono r
  rw [p.avg_smul _ (fun t => q.avg (G t))] at hr
  rw [joint_avg,joint_avg,joint_avg]
  simp only [Nat.cast_add,add_mul,Law.avg_add,Law.avg_const]
  exact add_le_add hl hr

/-- A single categorical draw contributes at most one occurrence. -/
theorem marked_draw (p : Law Ω) (A B : Ω → ℕ) (hb : ∀ t, B t ≤ 1) :
    Marked p A B := by
  intro f hf
  have he : (fun t => (A t : ℝ) * f (B t - 1)) = fun t => (A t : ℝ) * f 0 := by
    funext t
    rw [Nat.sub_eq_zero_of_le (hb t)]
  rw [he, p.avg_mul_const _ (fun t => (A t : ℝ))]
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun i _ => mul_nonneg (p.nonneg i) (Nat.cast_nonneg _))
  exact (p.avg_const _).symm.le.trans (p.avg_mono (fun _ => hf (Nat.zero_le _)))

theorem layers (f : ℕ → ℝ) (N m : ℕ) (hm : m ≤ N) :
    f m = f 0 + ∑ k ∈ range N, (f (k+1) - f k) * (if k < m then (1:ℝ) else 0) := by
  have e : (range N).filter (fun k => k < m) = range m := by
    ext k
    simp only [mem_filter,mem_range]
    omega
  simp only [mul_ite,mul_zero,mul_one,← sum_filter,e,sum_range_sub]
  ring

/-- Pass from an event inequality to a bound for an arbitrary monotone
    function of a bounded count by summing its successive differences. -/
theorem by_layers (p : Law Ω) (X : Ω → ℝ) (Y : Ω → ℕ) (N : ℕ)
    (hN : ∀ t, Y t ≤ N)
    (hnc : ∀ k, p.avg (fun t => X t * (if k < Y t then (1:ℝ) else 0)) ≤
      p.avg X * p.avg (fun t => if k < Y t then (1:ℝ) else 0))
    (f : ℕ → ℝ) (hf : Monotone f) :
    p.avg (fun t => X t * f (Y t)) ≤ p.avg X * p.avg (fun t => f (Y t)) := by
  let d := fun k => f (k+1) - f k
  let Z := fun k t => if k < Y t then (1:ℝ) else 0
  have e : (fun t => f (Y t)) = (fun t => f 0 + ∑ k ∈ range N, d k * Z k t) :=
    funext (fun t => layers f N _ (hN t))
  have e' : (fun t => X t * f (Y t)) =
      (fun t => X t * f 0 + ∑ k ∈ range N, d k * (X t * Z k t)) := by
    funext t
    rw [layers f N _ (hN t),mul_add,mul_sum]
    exact congrArg _ (sum_congr rfl fun k _ => mul_left_comm _ _ _)
  rw [e,e',p.avg_add (fun t => X t * f 0) _, p.avg_mul_const _ X,
    p.avg_add (fun _ => f 0) _, p.avg_const, p.avg_sum _ (fun k t => d k * (X t * Z k t)),
    p.avg_sum _ (fun k t => d k * Z k t),mul_add,mul_sum]
  apply add_le_add le_rfl
  apply sum_le_sum
  intro k _
  rw [p.avg_smul _ (fun t => X t * Z k t),p.avg_smul _ (Z k),mul_left_comm (p.avg X)]
  exact mul_le_mul_of_nonneg_left (hnc k) (sub_nonneg.mpr (hf (Nat.le_succ k)))

def present (e : Edge n) (T : Sample n) : ℝ := if e ∈ T.val then 1 else 0

def times (D : Finset (Edge n)) (T : Sample n) := (T.val ∩ D).card

theorem times_sum (D : Finset (Edge n)) (T : Sample n) :
    (times D T : ℝ) = ∑ e ∈ D, present e T := by
  simp only [times,present,sum_boole,filter_mem_eq_inter,inter_comm]

theorem present_layers {y : Vec n} (μ : TreeDist n y) (hμ : IsMaxEntropyLimit μ)
    (e : Edge n) (B : Finset (Edge n)) (he : e ∉ B) (k : ℕ) :
    (asLaw μ).avg (fun T => present e T * (if k < times B T then (1:ℝ) else 0)) ≤
      (asLaw μ).avg (present e) *
      (asLaw μ).avg (fun T => if k < times B T then (1:ℝ) else 0) := by
  let A := fun T : Finset (Edge n) => e ∈ T
  let H := fun T : Finset (Edge n) => k < (T ∩ B).card
  have hm : Monotone A := fun _ _ h => fun hi => h hi
  have hn : Monotone H := fun _ _ h => fun hi =>
    lt_of_lt_of_le hi (card_le_card (inter_subset_inter h Subset.rfl))
  have ha : EventDependsOn A {e} := by
    intro S T eq
    have hh := congrArg (fun W => e ∈ W) eq
    simpa only [A,mem_inter,mem_singleton, and_true,eq_iff_iff] using hh
  have hb : EventDependsOn H B := fun _ _ h => by simp only [H,h]
  have h := hμ.negAssoc_increasing hm hn ha hb (disjoint_singleton_left.mpr he)
  rw [← asLaw_event μ A,← asLaw_event μ H,← asLaw_event μ (fun T => A T ∧ H T)] at h
  have eq : (fun T => present e T * (if k < times B T then (1:ℝ) else 0)) =
      (fun T : Sample n => if A T.val ∧ H T.val then (1:ℝ) else 0) := by
    funext T
    by_cases ht : e ∈ T.val <;> simp [present,times,A,H,ht]
    by_cases hk : k < (T.val ∩ B).card <;> simp [hk]
  rw [eq]
  exact h

theorem present_mark {y : Vec n} (μ : TreeDist n y) (hμ : IsMaxEntropyLimit μ)
    (e : Edge n) (B : Finset (Edge n)) (f : ℕ → ℝ) (hf : Monotone f) :
    (asLaw μ).avg (fun T => present e T * f (times B T - 1)) ≤
      (asLaw μ).avg (present e) * (asLaw μ).avg (fun T => f (times B T)) := by
  have he := by_layers (asLaw μ) (present e) (times (B.erase e)) B.card
    (fun T => card_le_card (inter_subset_right.trans (erase_subset e B)))
    (present_layers μ hμ e _ (notMem_erase e B)) f hf
  refine le_trans ((asLaw μ).avg_mono ?_) (he.trans ?_)
  · intro T
    by_cases ht : e ∈ T.val
    · simp only [present,ht,ite_true,one_mul]
      apply hf
      unfold times
      rw [inter_erase]
      by_cases hb : e ∈ B
      · rw [card_erase_of_mem (mem_inter.mpr ⟨ht,hb⟩)]
      · rw [erase_eq_of_notMem (by simp [hb])]
        exact Nat.sub_le _ _
    · simp [present,ht]
  · refine mul_le_mul_of_nonneg_left ((asLaw μ).avg_mono ?_) ?_
    · intro T
      exact hf (card_le_card (inter_subset_inter Subset.rfl (erase_subset e B)))
    · apply sum_nonneg
      intro T _
      exact mul_nonneg ((asLaw μ).nonneg _) (ite_nonneg zero_le_one le_rfl)

theorem marked_tree {y : Vec n} (μ : TreeDist n y) (hμ : IsMaxEntropyLimit μ)
    (A B : Finset (Edge n)) : Marked (asLaw μ) (times A) (times B) := by
  intro f hf
  simp only [times_sum,sum_mul]
  rw [Law.avg_sum _ A (fun e T => present e T * f (times B T - 1)),
    Law.avg_sum _ A present,sum_mul]
  exact sum_le_sum fun e _ => present_mark μ hμ e B f hf

def lifted (D : Finset (Edge (n+1))) :=
  univ.filter (fun e : Edge n => Sym2.map Fin.castSucc e ∈ D)

def bit (D : Finset (Edge (n+1))) (i : RootLabel n) : ℕ :=
  if i.val ∈ D then 1 else 0

theorem counts_eq (D : Finset (Edge (n+1))) (T : Sample n) (i j : RootLabel n) :
    Exchange.count (sampled T i j) D = times (lifted D) T + bit D i + bit D j := by
  have he : T.val ∩ lifted D = T.val.filter (fun e => Sym2.map Fin.castSucc e ∈ D) := by
    ext e
    simp [lifted]
  have h : (↑(Exchange.count (sampled T i j) D) : ℝ) = sampleCost (indicator D) T i j :=
    congrFun (congrFun (congrFun (hits_cost D) T) i) j
  simp only [sampleCost,internal,indicator,sum_boole] at h
  apply Nat.cast_injective (R := ℝ)
  rw [h,times,he]
  simp only [bit,Nat.cast_add,apply_ite Nat.cast,Nat.cast_one,Nat.cast_zero]

abbrev Triple (n : ℕ) := (Sample n × RootLabel n) × RootLabel n

def allDraws (hx : x ∈ subtourLP (n+1)) (μ : TreeDist n (internal x)) : Law (Triple n) :=
  joint (joint (asLaw μ) (rootLaw hx)) (rootLaw hx)

def total (D : Finset (Edge (n+1))) (z : Triple n) :=
  Exchange.count (sampled z.1.1 z.1.2 z.2) D

theorem total_eq (D : Finset (Edge (n+1))) :
    total D = plus (plus (times (lifted D)) (bit D)) (bit D) := by
  funext z
  unfold plus total
  exact counts_eq D _ _ _

theorem total_marked (hx : x ∈ subtourLP (n+1)) (μ : TreeDist n (internal x))
    (hμ : IsMaxEntropyLimit μ) (D E : Finset (Edge (n+1))) :
    Marked (allDraws hx μ) (total D) (total E) := by
  have h := marked_draw (rootLaw hx) (bit D) (bit E) (fun t => by unfold bit; split <;> decide)
  rw [total_eq D,total_eq E,allDraws]
  exact marked_joint (marked_joint (marked_tree μ hμ (lifted D) (lifted E)) h) h

theorem all_avg (hx : x ∈ subtourLP (n+1)) (μ : TreeDist n (internal x))
    (f : Triple n → ℝ) :
    (allDraws hx μ).avg f = splitMean hx (asLaw μ) (fun T i j => f ((T,i),j)) := by
  rw [allDraws,joint_avg,joint_avg]
  rfl

theorem total_mean (hx : x ∈ subtourLP (n+1)) (μ : TreeDist n (internal x))
    (D : Finset (Edge (n+1))) :
    (allDraws hx μ).avg (fun z => (total D z : ℝ)) = lpCost (indicator D) x := by
  rw [all_avg]
  exact hits_mean hx μ D

theorem factorial_step (n k : ℕ) :
    (n.descFactorial (k+1) : ℝ) = (n : ℝ) * ((n-1).descFactorial k : ℝ) := by
  cases n with
  | zero => simp
  | succ n => rw [Nat.succ_descFactorial_succ,Nat.cast_mul,Nat.succ_sub_one]

theorem factorial_mono (k : ℕ) : Monotone (fun a : ℕ => (a.descFactorial k : ℝ)) :=
  fun _ _ h => Nat.cast_le.mpr (Nat.descFactorial_le _ h)

theorem factorial_avg {p : Law Ω} {A : Ω → ℕ} (h : Marked p A A) (k : ℕ) :
    p.avg (fun t => ((A t).descFactorial k : ℝ)) ≤
      (p.avg (fun t => (A t : ℝ))) ^ k := by
  induction k with
  | zero => simp [Law.avg_const]
  | succ k ih =>
    have hn : 0 ≤ p.avg (fun t => (A t : ℝ)) :=
      sum_nonneg fun t _ => mul_nonneg (p.nonneg _) (Nat.cast_nonneg _)
    simp only [factorial_step]
    rw [pow_succ']
    exact (h _ (factorial_mono k)).trans (mul_le_mul_of_nonneg_left ih hn)

theorem marked_factorial_avg {p : Law Ω} {A B : Ω → ℕ} (h : Marked p A B)
    (hb : Marked p B B) (k : ℕ) :
    p.avg (fun t => (A t : ℝ) * ((B t - 1).descFactorial k : ℝ)) ≤
      p.avg (fun t => (A t : ℝ)) * (p.avg (fun t => (B t : ℝ))) ^ k := by
  have hn : 0 ≤ p.avg (fun t => (A t : ℝ)) :=
    sum_nonneg fun t _ => mul_nonneg (p.nonneg _) (Nat.cast_nonneg _)
  exact (h _ (factorial_mono k)).trans (mul_le_mul_of_nonneg_left (factorial_avg hb k) hn)

end Count
open Reservations.Exterior.Trees.Count

/-- The second moment counts a marked D occurrence together with one
    different E occurrence. The extra root copy is counted separately. -/
theorem hits_bound (hx : x ∈ subtourLP (n+1)) (μ : TreeDist n (internal x))
    (hμ : IsMaxEntropyLimit μ) (D E : Finset (Edge (n+1))) (sub : D ⊆ E) :
    splitMean hx (asLaw μ) (fun T i j => hits D T i j * (hits E T i j - 1)) ≤
      lpCost (indicator D) x * lpCost (indicator E) x := by
  have h := total_marked hx μ hμ D E (fun m => (m : ℝ)) (fun _ _ h => Nat.cast_le.mpr h)
  rw [total_mean,total_mean,all_avg] at h
  refine le_trans (splitMean_mono hx (asLaw μ) ?_) h
  intro T i j
  change (Exchange.count (sampled T i j) D : ℝ) *
    ((Exchange.count (sampled T i j) E : ℝ) - 1) ≤
    (Exchange.count (sampled T i j) D : ℝ) * ((Exchange.count (sampled T i j) E - 1 : ℕ) : ℝ)
  by_cases hn : Exchange.count (sampled T i j) D = 0
  · simp [hn]
  have he : 1 ≤ Exchange.count (sampled T i j) E := by
    have hh : Exchange.count (sampled T i j) D ≤ Exchange.count (sampled T i j) E :=
      Multiset.card_le_card (Multiset.monotone_filter_right _ (fun _ h => sub h))
    omega
  rw [Nat.cast_sub he,Nat.cast_one]

/-- Higher marked factorial moments. For the truncation at 21 this
    avoids paying the much larger loss from a second moment alone. -/
theorem hits_factorial (hx : x ∈ subtourLP (n+1)) (μ : TreeDist n (internal x))
    (hμ : IsMaxEntropyLimit μ) (D E : Finset (Edge (n+1))) (k : ℕ) :
    splitMean hx (asLaw μ) (fun T i j => hits D T i j *
      ((Exchange.count (sampled T i j) E - 1).descFactorial k : ℝ)) ≤
      lpCost (indicator D) x * lpCost (indicator E) x ^ k := by
  have h := marked_factorial_avg (total_marked hx μ hμ D E) (total_marked hx μ hμ E E) k
  rw [total_mean,total_mean,all_avg] at h
  exact h

/-- If the total number of exits is larger than the cutoff, each
    marked one admits at least k! ordered selections of k others. -/
theorem hits_tail (hx : x ∈ subtourLP (n+1)) (μ : TreeDist n (internal x))
    (hμ : IsMaxEntropyLimit μ) (D E : Finset (Edge (n+1))) (k : ℕ) :
    splitMean hx (asLaw μ) (fun T i j =>
      if k < Exchange.count (sampled T i j) E then hits D T i j else 0) ≤
      lpCost (indicator D) x * lpCost (indicator E) x ^ k / k.factorial := by
  apply (le_div_iff₀ (by exact_mod_cast Nat.factorial_pos k : (0:ℝ) < k.factorial)).mpr
  refine le_trans ?_ (hits_factorial hx μ hμ D E k)
  unfold splitMean
  simp only [← Law.avg_mul_const]
  refine Law.avg_mono _ (fun T => Law.avg_mono _ (fun i => Law.avg_mono _ (fun j => ?_)))
  split
  · rename_i hk
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr
    rw [← Nat.descFactorial_self k]
    exact Nat.descFactorial_le k (by omega)
  · rw [zero_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

end Reservations.Exterior.Trees
