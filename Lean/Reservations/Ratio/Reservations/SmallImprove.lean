import Reservations.Sublist

/-!
# The small sublist estimate above the pole cap

After conditioning on the parent tree, disjoint exit sets remain
negatively associated. In particular a nonempty set of exits has
nonpositive covariance with the number of exits of the other children.
Bonferroni's inequality and the Bernoulli singleton estimate then give
the two-pole function F from Section 5.
-/

noncomputable section
namespace Reservations.Exterior.Single
open Finset TSPGap Trees Exchange
open Reservations.Exterior.Trees.Count
open Trees.Conditioned
open scoped Classical
set_option maxHeartbeats 850000

variable {Ω Γ I : Type} [Fintype Ω] [Fintype Γ]

/-- Monotone functions of B have nonpositive covariance with A. -/
def Anti (q : Law Ω) (A B : Ω → ℕ) : Prop :=
  ∀ f : ℕ → ℝ, Monotone f →
    q.avg (fun t => (A t:ℝ) * f (B t)) ≤
      q.avg (fun t => (A t:ℝ)) * q.avg (fun t => f (B t))

theorem anti_shift {p : Law Ω} {A B : Ω → ℕ} (hp : Anti p A B)
    (f : ℕ → ℝ) (hf : Monotone f) (a : ℕ) :
    p.avg (fun t => (A t:ℝ) * f (B t+a)) ≤
      p.avg (fun t => (A t:ℝ)) * p.avg (fun t => f (B t+a)) :=
  hp (fun m => f (m+a)) (fun _ _ h => hf (Nat.add_le_add_right h a))

theorem anti_joint {p : Law Ω} {q : Law Γ} {A B : Ω → ℕ} {C D : Γ → ℕ}
    (hp : Anti p A B) (hq : Anti q C D) :
    Anti (joint p q) (plus A C) (plus B D) := by
  unfold plus
  intro f hf
  let G := fun t u => f (B t + D u)
  have l (u) : p.avg (fun t => (A t : ℝ) * G t u) ≤
      p.avg (fun t => (A t : ℝ)) * p.avg (fun t => G t u) :=
    anti_shift hp f hf (D u)
  have r (t) : q.avg (fun u => (C u : ℝ) * G t u) ≤
      q.avg (fun u => (C u : ℝ)) * q.avg (G t) := by
    simpa only [G,Nat.add_comm (B t)] using anti_shift hq f hf (B t)
  have hl := q.avg_mono l
  rw [q.avg_smul _ (fun u => p.avg (fun t => G t u)), ← p.avg_swap q G,
    ← p.avg_swap q (fun t u => (A t : ℝ) * G t u)] at hl
  have hr := p.avg_mono r
  rw [p.avg_smul _ (fun t => q.avg (G t))] at hr
  rw [joint_avg,joint_avg,joint_avg]
  simp only [Nat.cast_add,add_mul,Law.avg_add,Law.avg_const]
  exact add_le_add hl hr

theorem anti_draw (q : Law Ω) (A B : Ω → ℕ) (h : ∀ t, A t = 0 ∨ B t = 0) :
    Anti q A B := by
  intro f hf
  have he : (fun t => (A t:ℝ)*f (B t)) = (fun t => (A t:ℝ)*f 0) := by
    funext t
    rcases h t with h|h <;> simp [h]
  rw [he,q.avg_mul_const _ (fun t => (A t:ℝ))]
  refine mul_le_mul_of_nonneg_left ((q.avg_const _).symm.le.trans (q.avg_mono ?_)) ?_
  · exact fun _ => hf (Nat.zero_le _)
  · exact sum_nonneg fun t _ => mul_nonneg (q.nonneg _) (Nat.cast_nonneg _)

variable {n : ℕ} {x : Vec (n+1)}

theorem anti_tree (P : Finset (Fin n)) (ν : TreeDist n (internal x))
    (hν : IsMaxEntropyLimit ν) (hP : P.Nonempty) (hp : 0 < ν.probEvent (InducesTreeOn P))
    (A B : Finset (Edge n)) (ha : ExteriorLabels P A) (hb : ExteriorLabels P B)
    (hd : Disjoint A B) : Anti (onRegion ν P hp) (times A) (times B) := by
  intro f hf
  simp only [times_sum,sum_mul]
  rw [Law.avg_sum _ A (fun e T => present e T * f (times B T)),
    Law.avg_sum _ A present,sum_mul]
  apply sum_le_sum
  intro e he
  exact by_layers (onRegion ν P hp) (present e) (times B) B.card
    (fun _ => card_le_card inter_subset_right)
    (exterior_layers ν P hν hP hp e B (disjoint_left.mp hd he) (ha e he) hb) f hf

theorem anti_counts (P : Finset (Fin n)) (hx : x ∈ subtourLP (n+1))
    (ν : TreeDist n (internal x)) (hν : IsMaxEntropyLimit ν) (hP : P.Nonempty)
    (hp : 0 < ν.probEvent (InducesTreeOn P))
    {D E : Finset (Edge (n+1))} (hd : D ⊆ cutEdges (P.image Fin.castSucc))
    (he : E ⊆ cutEdges (P.image Fin.castSucc)) (hdis : Disjoint D E) :
    Anti (draws P hx ν hp) (total D) (total E) := by
  have hj : Disjoint (lifted D) (lifted E) :=
    disjoint_left.mpr fun _ h k => disjoint_left.mp hdis (mem_filter.mp h).2 (mem_filter.mp k).2
  have h := anti_draw (rootLaw hx) (bit D) (bit E) (fun t => by
    by_cases ht : t.val ∈ D
    · exact .inr (ite_eq_right (disjoint_left.mp hdis ht))
    · exact .inl (ite_eq_right ht))
  rw [total_eq D,total_eq E,draws]
  exact anti_joint (anti_joint
    (anti_tree P ν hν hP hp _ _ (away_cut P hd) (away_cut P he) hj) h) h

def yes (a : ℕ) : ℝ := if a = 1 then 1 else 0
def nonempty (a : ℕ) : ℝ := if 0 < a then 1 else 0

/-- The pair probability is bounded using the event of any positive
    count. A count outside its singleton event is either zero or at
    least two. -/
theorem pair_bound (q : Law Ω) (X Y : Ω → ℕ) (h : Anti q Y X) :
    q.avg (fun w => yes (X w) * (Y w:ℝ)) ≤
      (q.avg (fun w => yes (X w)) + q.avg (fun w => (X w:ℝ))) / 2 *
      q.avg (fun w => (Y w:ℝ)) := by
  have hmono : Monotone nonempty := by
    intro a b hab
    unfold nonempty
    split_ifs <;> norm_num
    omega
  have pt (a : ℕ) : yes a ≤ nonempty a ∧ nonempty a ≤ (1/2) * (yes a + (a:ℝ)) := by
    rcases Nat.eq_zero_or_pos a with ha|ha
    · subst a
      norm_num [yes,nonempty]
    by_cases h1 : a = 1
    · subst a
      norm_num [yes,nonempty]
    have h2 : (2:ℝ) ≤ a := by exact_mod_cast (by omega : 2 ≤ a)
    simp [yes,nonempty,ha,h1]
    linarith
  have hm := h nonempty hmono
  have hu := q.avg_mono (fun w => (pt (X w)).2)
  rw [q.avg_smul _ (fun w => yes (X w)+(X w:ℝ)),q.avg_add (fun w => yes (X w))
    (fun w => (X w:ℝ))] at hu
  refine le_trans (q.avg_mono ?_) (hm.trans ?_)
  · intro w
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (pt (X w)).1 (Nat.cast_nonneg _)
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith only [hu])
      (sum_nonneg fun t _ => mul_nonneg (q.nonneg _) (Nat.cast_nonneg _))

/-- Bonferroni through pairs with independent thinning probabilities. -/
theorem bonferroni (S : Finset I) (a : I → ℝ)
    (ha : ∀ i ∈ S, 0 ≤ a i ∧ a i ≤ 1) :
    (∑ i ∈ S, a i) - ((∑ i ∈ S, a i)^2 - ∑ i ∈ S, (a i)^2)/2 ≤
      1 - ∏ i ∈ S, (1-a i) ∧
    1 - ∏ i ∈ S, (1-a i) ≤ ∑ i ∈ S, a i := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    obtain ⟨hl,hu⟩ := ih (fun _ h => ha _ (mem_insert_of_mem h))
    obtain ⟨h0,h1⟩ := ha i (mem_insert_self ..)
    have hpr' : (∏ i ∈ S, (1-a i)) ≤ 1 := prod_le_one₀
      (fun j hj => sub_nonneg.mpr (ha j (mem_insert_of_mem hj)).2)
      (fun j hj => sub_le_self _ (ha j (mem_insert_of_mem hj)).1)
    simp only [sum_insert hi,prod_insert hi]
    constructor
    · linarith only [hl,mul_le_mul_of_nonneg_left hu h0]
    · linarith only [hu,mul_le_mul_of_nonneg_left hpr' h0]


theorem pair_point (S : Finset I) (N : I → ℕ) (r : I → ℝ)
    (hr : ∀ i ∈ S, 0 ≤ r i ∧ r i ≤ 1) :
    (∑ i ∈ S, (1-r i) * (yes (N i) -
      (1/2) * (yes (N i) * ((∑ j ∈ S.erase i, N j : ℕ):ℝ)))) ≤ hit S N r := by
  let a := fun i => (1-r i) * yes (N i)
  have ha (i) (hi : i ∈ S) : 0 ≤ a i ∧ a i ≤ 1 := by
    by_cases h : N i = 1
    · simpa [a,yes,h] using
        And.intro (sub_nonneg.mpr (hr i hi).2) (sub_le_self 1 (hr i hi).1)
    · simp [a,yes,h]
  have hh : hit S N r = 1 - ∏ i ∈ S, (1-a i) := by
    rw [hit,prod_filter]
    congr 1
    refine prod_congr rfl fun i _ => ?_
    by_cases h : N i = 1 <;> simp [a,yes,h]
  rw [hh]
  refine le_trans ?_ (bonferroni S a ha).1
  rw [sq, sum_mul,← sum_sub_distrib,sum_div,← sum_sub_distrib]
  apply sum_le_sum
  intro i hi
  have hm : (∑ j ∈ S.erase i, a j) ≤ ((∑ j ∈ S.erase i, N j : ℕ):ℝ) := by
    rw [Nat.cast_sum]
    refine sum_le_sum fun j hj => ?_
    by_cases hn : N j = 1
    · rw [hn,Nat.cast_one]
      exact (ha j (mem_erase.mp hj).2).2
    · simp [a,yes,hn]
  have hp := mul_le_mul_of_nonneg_left hm (ha i hi).1
  rw [← add_sum_erase S a hi]
  unfold a at *
  linarith only [hp]

def F (x M : ℝ) := Real.exp (-x) * (1 - (M-x)/4) - (M-x)/4

/-- At low mean the coefficient of the singleton mass is nonnegative.
    This permits substituting the exponential estimate for a child. -/
theorem pair_scalar {M x y π c : ℝ} (he : y = M - x) (hx : 0 ≤ x)
    (hu : M ≤ 0.70) (hp : x * Real.exp (-x) ≤ π) (hc : c ≤ (π+x)/2*y) :
    x * F x M ≤ π - (1/2)*c := by
  have h := mul_le_mul_of_nonneg_right hp (by linarith : 0 ≤ 1 - (M-x)/4)
  rw [he] at hc
  unfold F
  linarith only [h,hc]

/-- Joint bound for a fixed low-mean sublist under arbitrary independent
    removals. X counts the exits of one child, Y all other exits in the list. -/
theorem pair_mean (q : Law Ω) (S : Finset I) (N : Ω → I → ℕ) (m : I → ℝ)
    (hm : ∀ i ∈ S, q.avg (fun z => (N z i:ℝ)) = m i)
    (hmass : (∑ i ∈ S, m i) ≤ 0.70)
    (anti : ∀ i ∈ S, Anti q (fun z => ∑ j ∈ S.erase i, N z j) (fun z => N z i))
    (trials : ∀ i ∈ S, Trials.IndependentSum q (fun z => N z i))
    (r : I → ℝ) (hr : ∀ i ∈ S, 0 ≤ r i ∧ r i ≤ 1) :
    (∑ i ∈ S, (1-r i) * (m i * F (m i) (∑ j ∈ S, m j))) ≤
      q.avg (fun z => hit S (N z) r) := by
  let y := fun i z => ∑ j ∈ S.erase i, N z j
  let Z := fun i z => yes (N z i)
  let W := fun i z => Z i z * (y i z:ℝ)
  have h0 (i) (hi : i ∈ S) : 0 ≤ m i := (hm i hi) ▸
    (show 0 ≤ q.avg (fun z => (N z i:ℝ)) from
      sum_nonneg fun z _ => mul_nonneg (q.nonneg _) (Nat.cast_nonneg _))
  have point (z : Ω) : ∑ i ∈ S, (1-r i)*(Z i z - (1/2)*W i z) ≤ hit S (N z) r :=
    pair_point S (N z) r hr
  have h := q.avg_mono point
  rw [q.avg_sum S (fun i z => (1-r i)*(Z i z - (1/2)*W i z))] at h
  refine le_trans (sum_le_sum ?_) h
  intro i hi
  have hM := single_le_sum h0 hi
  have hs : m i * Real.exp (-(m i)) ≤ q.avg (Z i) :=
    ((trials i hi).lower (hm i hi)).2 (by linarith only [hM,hmass])
  have hp : q.avg (W i) ≤ (q.avg (Z i)+m i)/2 * q.avg (fun z => (y i z:ℝ)) := by
    rw [← hm i hi]
    exact pair_bound q (fun z => N z i) (y i) (anti i hi)
  have he : q.avg (fun z => (y i z:ℝ)) = (∑ j ∈ S, m j)-m i := by
    simp only [y,Nat.cast_sum]
    rw [q.avg_sum (S.erase i) (fun j z => (N z j:ℝ)),← sum_erase_eq_sub hi]
    exact sum_congr rfl fun j hj => hm j (mem_erase.mp hj).2
  rw [q.avg_smul _ (fun z => Z i z-(1/2)*W i z),q.avg_sub (Z i) (fun z => (1/2)*W i z),
    q.avg_smul _ (W i)]
  exact mul_le_mul_of_nonneg_left (pair_scalar he (h0 i hi) hmass hs hp) (sub_nonneg.mpr (hr i hi).2)

theorem graph_pairs (P : Finset (Fin n)) (hx : x ∈ subtourLP (n+1))
    (ν : TreeDist n (internal x)) (hν : IsMaxEntropyLimit ν) (hP : P.Nonempty)
    (hp : 0 < ν.probEvent (InducesTreeOn P)) (S : Finset I) (D : I → Finset (Edge (n+1)))
    (hd : ∀ i ∈ S, D i ⊆ cutEdges (P.image Fin.castSucc))
    (dis : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (D i) (D j))
    (r : I → ℝ) (hr : ∀ i ∈ S, 0 ≤ r i ∧ r i ≤ 1) :
    let q := draws P hx ν hp
    let m := fun i => q.avg (fun z => (total (D i) z:ℝ))
    (∑ i ∈ S, m i) ≤ 0.70 →
    (∑ i ∈ S, (1-r i) * (m i * F (m i) (∑ j ∈ S, m j))) ≤
      q.avg (fun z => hit S (fun j => total (D j) z) r) := by
  intro q m hmass
  refine pair_mean q S (fun z j => total (D j) z) m (fun _ _ => rfl) hmass ?_
    (fun i _ => sampled_bernoulli P hx ν hν hP hp _) r hr
  intro i hi
  let B := (S.erase i).biUnion D
  have hb : B ⊆ cutEdges (P.image Fin.castSucc) := by
    intro e he
    obtain ⟨j,hj,h⟩ := mem_biUnion.mp he
    exact hd j (mem_erase.mp hj).2 h
  have hdis : Disjoint B (D i) := by
    refine disjoint_left.mpr fun e he he' => ?_
    obtain ⟨j,hj,h⟩ := mem_biUnion.mp he
    exact disjoint_left.mp (dis j (mem_erase.mp hj).2 i hi (mem_erase.mp hj).1) h he'
  have ht : total B = fun z => ∑ j ∈ S.erase i, total (D j) z := by
    funext z
    exact count_union _ _ D (fun j hj k hk => dis j (mem_erase.mp hj).2 k (mem_erase.mp hk).2)
  rw [← ht]
  exact anti_counts P hx ν hν hP hp hb (hd i hi) hdis

end Reservations.Exterior.Single
