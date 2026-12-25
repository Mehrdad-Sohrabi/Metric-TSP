import RecursiveTSP.Pricing

/-!
# Converting a signed projection into a tour

This module treats the occurrence graph after identifying the two twins and
discarding the twin edge. Indices distinguish multiple physical copies of a
single label. A repair label can differ from both purchased copies.

The graph input consists of a hierarchy of valid group adjacencies, loop-free
labels, and an even selection. The price comparison takes a signed projection
inequality as input. The construction of the directed LP and the existence of a
profitable projection are separate obligations.
-/

noncomputable section
namespace Reservations.Cover

open Finset TSPGap RecursiveTSP.Pricing

variable {n : ℕ} {I K ρ Y : Type}

abbrev Edge (n : ℕ) := Sym2 (Fin n)

/-- The group labels and the extras need not be injective. -/
structure Groups (n : ℕ) (I K : Type) where
  left : I → Edge n
  right : I → Edge n
  repair : I → Edge n
  extra : K → Edge n

structure Choice (I K : Type) where
  left : I → Bool
  right : I → Bool
  extra : K → Bool

/-- The two endpoints can be anywhere within their respective children. -/
def Joins (e : Edge n) (A B : Set (Fin n)) : Prop :=
  ∃ u ∈ A, ∃ v ∈ B, u ≠ v ∧ e = s(u,v)

/-- A binary merger certificate. Combining children in a tree order permits
different endpoints in the two directions, even at the same merger. -/
inductive Spans (G : Groups n I K) : Set (Fin n) → Prop where
  | singleton (u : Fin n) : Spans G {u}
  | merge {A B : Set (Fin n)} (i : I) (a : Spans G A) (b : Spans G B)
      (l : Joins (G.left i) A B) (r : Joins (G.right i) A B)
      (m : Joins (G.repair i) A B) : Spans G (A ∪ B)

/-- Physical labels after removing the loops made by twin identification. -/
def Groups.Loopless (G : Groups n I K) : Prop :=
  (∀ i, ¬(G.left i).IsDiag) ∧ (∀ i, ¬(G.right i).IsDiag) ∧
  (∀ i, ¬(G.repair i).IsDiag) ∧ (∀ k, ¬(G.extra k).IsDiag)

/-- A multigraph containing at least one of the three alternatives for every
group connects all the cities of every certified subtree. -/
theorem Spans.reachable {G : Groups n I K} {M : Edges n}
    (hM : ∀ i, G.left i ∈ M ∨ G.right i ∈ M ∨ G.repair i ∈ M)
    {S : Set (Fin n)} (h : Spans G S) :
    ∀ x ∈ S, ∀ y ∈ S, (support M).Reachable x y := by
  induction h with
  | singleton u =>
    intro x hx y hy
    rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy]
  | @merge A B i _ _ l r m ihA ihB =>
    obtain ⟨e, he, hjoin⟩ : ∃ e ∈ M, Joins e A B := by
      rcases hM i with hi | hi | hi
      · exact ⟨_, hi, l⟩
      · exact ⟨_, hi, r⟩
      · exact ⟨_, hi, m⟩
    obtain ⟨u, hu, v, hv, hne, rfl⟩ := hjoin
    have huv : (support M).Adj u v := ⟨he, hne⟩
    intro x hx y hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact ihA x hx y hy
    · exact (ihA x hx u hu).trans (huv.reachable.trans (ihB v hv y hy))
    · exact (ihB x hx v hv).trans (huv.reachable.symm.trans (ihA u hu y hy))
    · exact ihB x hx y hy

variable [Fintype I] [Fintype K]

def chosen (f : I → Bool) : Finset I := univ.filter (fun i => f i = true)

def Groups.used (G : Groups n I K) (b : Choice I K) : Edges n :=
  copies (chosen b.left) G.left + copies (chosen b.right) G.right +
    copies (chosen b.extra) G.extra

def Groups.patches (G : Groups n I K) (b : Choice I K) : Edges n :=
  copies (chosen (fun i => !(b.left i || b.right i))) G.repair

def Groups.repaired (G : Groups n I K) (b : Choice I K) : Edges n :=
  G.used b + G.patches b + G.patches b

theorem Groups.repaired_connected (G : Groups n I K) (b : Choice I K)
    [Nonempty (Fin n)] (h : Spans G Set.univ) :
    (support (G.repaired b)).Connected := by
  have hM : ∀ i, G.left i ∈ G.repaired b ∨ G.right i ∈ G.repaired b ∨
      G.repair i ∈ G.repaired b := by
    intro i
    simp only [repaired, used, patches, Multiset.mem_add]
    by_cases hl : b.left i = true
    · exact .inl (.inl (.inl (.inl (.inl (mem_copies.mpr
        ⟨i, by simp [chosen, hl], rfl⟩)))))
    by_cases hr : b.right i = true
    · exact .inr (.inl (.inl (.inl (.inl (.inr (mem_copies.mpr
        ⟨i, by simp [chosen, hr], rfl⟩))))))
    exact .inr (.inr (.inr (mem_copies.mpr ⟨i, by simp [chosen, hl, hr], rfl⟩)))
  exact ⟨fun x y => h.reachable hM x (Set.mem_univ _) y (Set.mem_univ _)⟩

theorem Groups.repaired_loopless {G : Groups n I K} (h : G.Loopless) (b : Choice I K) :
    ∀ e ∈ G.repaired b, ¬e.IsDiag := by
  intro e he
  simp only [repaired, used, patches, Multiset.mem_add, mem_copies] at he
  rcases he with (((⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) | ⟨k, _, rfl⟩) |
      ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩
  · exact h.1 i
  · exact h.2.1 i
  · exact h.2.2.2 k
  · exact h.2.2.1 i
  · exact h.2.2.1 i

theorem Groups.repaired_even (G : Groups n I K) (b : Choice I K)
    (h : ∀ v, Even (mdeg (G.used b) v)) :
    ∀ v, Even (mdeg (G.repaired b) v) := by
  intro v
  rw [repaired, mdeg_add, mdeg_add, add_assoc]
  exact (h v).add (Even.add_self _)

def bit (x : Bool) : ℝ := if x then 1 else 0

/-- The four possibilities for a group, including the repair when both
occurrences are absent. This is equation (7.3) (`cov:bits`). -/
theorem pair_identity (m s t : ℝ) (i j : Bool) :
    s * bit i + t * bit j + 2 * m * bit (!(i || j)) =
      2 * m - (m * bit (i ^^ j) - (s - m) * bit i - (t - m) * bit j) := by
  cases i <;> cases j <;> simp [bit] <;> ring

variable (c : Edge n → ℝ)

def Groups.minimum (G : Groups n I K) (c : Edge n → ℝ) := ∑ i, c (G.repair i)

def Groups.physical (G : Groups n I K) (c : Edge n → ℝ) :=
  (∑ i, c (G.left i)) + (∑ i, c (G.right i)) + ∑ k, c (G.extra k)

def Groups.Cheapest (G : Groups n I K) (c : Edge n → ℝ) : Prop :=
  ∀ i, c (G.repair i) ≤ c (G.left i) ∧ c (G.repair i) ≤ c (G.right i)

def Groups.score (G : Groups n I K) (c : Edge n → ℝ) (b : Choice I K) :=
  (∑ i, c (G.repair i) * bit (b.left i ^^ b.right i)) -
    (∑ i, (c (G.left i) - c (G.repair i)) * bit (b.left i)) -
    (∑ i, (c (G.right i) - c (G.repair i)) * bit (b.right i)) -
    ∑ k, c (G.extra k) * bit (b.extra k)

theorem cost_chosen (f : I → Bool) (label : I → Edge n) :
    cost c (copies (chosen f) label) = ∑ i, c (label i) * bit (f i) := by
  rw [cost_copies, chosen, sum_filter]
  apply sum_congr rfl
  intro i _
  cases hi : f i <;> simp [bit]

theorem Groups.cost_repaired (G : Groups n I K) (b : Choice I K) :
    cost c (G.repaired b) = 2 * G.minimum c - G.score c b := by
  have h := sum_congr (s₁ := (univ : Finset I)) rfl
    (fun i _ => pair_identity (c (G.repair i)) (c (G.left i)) (c (G.right i))
      (b.left i) (b.right i))
  simp only [sum_add_distrib, sum_sub_distrib, mul_assoc, ← mul_sum] at h
  simp only [repaired, used, patches, cost_add, cost_chosen, minimum, score]
  linarith only [h]

theorem Groups.two_minimum_le (G : Groups n I K) (hc : IsMetric c)
    (h : G.Cheapest c) : 2 * G.minimum c ≤ G.physical c := by
  have hl := sum_le_sum (s := univ) (fun i _ => (h i).1)
  have hr := sum_le_sum (s := univ) (fun i _ => (h i).2)
  have he : 0 ≤ ∑ k, c (G.extra k) := sum_nonneg fun _ _ => hc.nonneg _
  unfold minimum physical
  linarith

/-- Euler's theorem and shortcutting in the original metric. No degree or
connectivity condition on the repaired multigraph is an input. -/
theorem Groups.tour_of_choice (G : Groups n I K) (hn : 3 ≤ n) (hc : IsMetric c)
    (hl : G.Loopless) (hs : Spans G Set.univ) (b : Choice I K)
    (he : ∀ v, Even (mdeg (G.used b) v)) :
    ∃ (v : Fin n) (w : (⊤ : SimpleGraph (Fin n)).Walk v v),
      w.IsHamiltonianCycle ∧ tourCost c w ≤ 2 * G.minimum c - G.score c b := by
  let _ : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [← G.cost_repaired c b]
  exact euler_tour hn hc _ (repaired_loopless hl b) (G.repaired_even b he)
    (G.repaired_connected b hs)

/-- Mark rows record parity of the two primary rows. -/
structure Rows (I K ρ : Type) where
  mark : I → ρ
  left : I → ρ
  right : I → ρ
  extra : K → ρ

def Rows.read (R : Rows I K ρ) (f : ρ → Bool) : Choice I K :=
  ⟨fun i => f (R.left i), fun i => f (R.right i), fun k => f (R.extra k)⟩

def Rows.Ordinary (R : Rows I K ρ) (r : ρ) : Prop :=
  (∃ i, R.left i = r) ∨ (∃ i, R.right i = r) ∨ ∃ k, R.extra k = r

variable [DecidableEq ρ]

def gather (a : I → ρ) (w : I → ℝ) (r : ρ) : ℝ :=
  ∑ i, if a i = r then w i else 0

/-- Aggregate repeated rows, including coincidences between ordinary and mark
rows. This aggregation is linear over all evaluation functions. -/
theorem gather_dot [Fintype ρ] (a : I → ρ) (w : I → ℝ) (f : ρ → ℝ) :
    ∑ r, gather a w r * f r = ∑ i, w i * f (a i) := by
  simp only [gather, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

theorem gather_nonneg (a : I → ρ) {w : I → ℝ} (hw : ∀ i, 0 ≤ w i) (r : ρ) :
    0 ≤ gather a w r := by
  exact sum_nonneg fun i _ => ite_nonneg (hw i) le_rfl

theorem gather_zero (a : I → ρ) (w : I → ℝ) {r : ρ} (hr : ∀ i, a i ≠ r) :
    gather a w r = 0 := by
  exact sum_eq_zero fun i _ => ite_eq_right (hr i)

def Groups.weight (G : Groups n I K) (c : Edge n → ℝ) (R : Rows I K ρ) (r : ρ) :=
  gather R.mark (fun i => c (G.repair i)) r -
  gather R.left (fun i => c (G.left i) - c (G.repair i)) r -
  gather R.right (fun i => c (G.right i) - c (G.repair i)) r -
  gather R.extra (fun k => c (G.extra k)) r

theorem Groups.off_ordinary (G : Groups n I K) (hc : IsMetric c) (R : Rows I K ρ)
    (r : ρ) (hr : ¬ R.Ordinary r) : 0 ≤ G.weight c R r := by
  have h₁ : ∀ i, R.left i ≠ r := fun i h => hr (.inl ⟨i, h⟩)
  have h₂ : ∀ i, R.right i ≠ r := fun i h => hr (.inr (.inl ⟨i, h⟩))
  have h₃ : ∀ k, R.extra k ≠ r := fun k h => hr (.inr (.inr ⟨k, h⟩))
  rw [weight, gather_zero _ _ h₁, gather_zero _ _ h₂, gather_zero _ _ h₃,
    sub_zero, sub_zero, sub_zero]
  exact gather_nonneg _ (fun i => hc.nonneg _) _

theorem Groups.zero_weight [Zero ρ] (G : Groups n I K) (hc : IsMetric c)
    (hm : G.Cheapest c) (R : Rows I K ρ) (hn : ∀ i, R.mark i ≠ 0) :
    G.weight c R 0 ≤ 0 := by
  rw [weight, gather_zero _ _ hn]
  have ha := gather_nonneg R.left (fun i => sub_nonneg.mpr (hm i).1) 0
  have hb := gather_nonneg R.right (fun i => sub_nonneg.mpr (hm i).2) 0
  have hx := gather_nonneg R.extra (fun k => hc.nonneg (G.extra k)) 0
  linarith only [ha, hb, hx]

variable [Fintype ρ]

theorem Groups.dot (G : Groups n I K) (R : Rows I K ρ) (f : ρ → ℝ) :
    ∑ r, G.weight c R r * f r =
    (∑ i, c (G.repair i) * f (R.mark i)) -
      (∑ i, (c (G.left i) - c (G.repair i)) * f (R.left i)) -
      (∑ i, (c (G.right i) - c (G.repair i)) * f (R.right i)) -
      ∑ k, c (G.extra k) * f (R.extra k) := by
  simp only [weight, sub_mul, sum_sub_distrib, gather_dot]

theorem Groups.total (G : Groups n I K) (R : Rows I K ρ) :
    ∑ r, G.weight c R r = 3 * G.minimum c - G.physical c := by
  have h := G.dot c R (fun _ => 1)
  simp only [mul_one, sum_sub_distrib] at h
  unfold minimum physical
  linarith only [h]

variable [Zero ρ]

/-- Unequal primary rows give a nonzero mark. Omitting the zero row can only
increase the total weight, even if some ordinary rows are zero. -/
theorem Groups.total_le (G : Groups n I K) (hc : IsMetric c) (hm : G.Cheapest c)
    (R : Rows I K ρ) (hn : ∀ i, R.mark i ≠ 0) :
    3 * G.minimum c - G.physical c ≤ ∑ r ∈ univ.erase 0, G.weight c R r := by
  rw [← G.total c R, ← add_sum_erase _ _ (mem_univ 0)]
  exact add_le_of_nonpos_left (G.zero_weight c hc hm R hn)

theorem Groups.score_eq (G : Groups n I K) (R : Rows I K ρ) (f : ρ → Bool)
    (h₀ : f 0 = false) (hx : ∀ i, f (R.mark i) = (f (R.left i) ^^ f (R.right i))) :
    G.score c (R.read f) = ∑ r ∈ univ.erase 0, G.weight c R r * bit (f r) := by
  have h := G.dot c R (fun r => bit (f r))
  rw [← add_sum_erase _ _ (mem_univ 0)] at h
  have hb : bit (f 0) = 0 := by simp [bit, h₀]
  simp only [hb, mul_zero, zero_add, hx] at h
  exact h.symm

def p : ℝ := 0.54534359
def pHat : ℝ := 0.5453406
def mu : ℝ := 1.07248769684326

/-- The price discrepancy is paid once, independently of the number of
groups and copies. -/
theorem price_bound {M C s : ℝ} (hC : 2*M ≤ C) (hM : M ≤ mu)
    (hs : pHat * (3*M-C) ≤ s) :
    2*M-s ≤ p*C+(2-3*p)*M+mu*(p-pHat) := by
  unfold p pHat at *
  linarith only [hC, hM, hs]

/-- Input required from Theorem 13.1 (`sig:projection`). It suffices to control
nonzero rows and it is enough to impose a sign condition off the ordinary rows.
Rows absent from the occurrence graph receive weight zero. -/
def Projection (R : Rows I K ρ) (hit : Y → ρ → Bool) : Prop :=
  ∀ w : ρ → ℝ, (∀ r, ¬ R.Ordinary r → 0 ≤ w r) →
    (∀ r, ¬ R.Ordinary r → (∀ i, R.mark i ≠ r) → w r = 0) →
    ∃ y, pHat * (∑ r ∈ univ.erase 0, w r) ≤
      ∑ r ∈ univ.erase 0, w r * bit (hit y r)

omit [Fintype ρ] [Zero ρ] in
theorem Groups.off_support (G : Groups n I K) (R : Rows I K ρ)
    (r : ρ) (hr : ¬ R.Ordinary r) (hm : ∀ i, R.mark i ≠ r) :
    G.weight c R r = 0 := by
  have h₁ : ∀ i, R.left i ≠ r := fun i h => hr (.inl ⟨i, h⟩)
  have h₂ : ∀ i, R.right i ≠ r := fun i h => hr (.inr (.inl ⟨i, h⟩))
  have h₃ : ∀ k, R.extra k ≠ r := fun k h => hr (.inr (.inr ⟨k, h⟩))
  rw [weight, gather_zero _ _ hm, gather_zero _ _ h₁, gather_zero _ _ h₂,
    gather_zero _ _ h₃, sub_zero, sub_zero, sub_zero]

/-- The conversion of a row projection to a Hamiltonian cycle, for a
normalized LP objective. The three row assumptions describe the cycle basis,
while the projection inequality is a separate input. -/
theorem Groups.tour_of_projection (G : Groups n I K) (hn : 3 ≤ n)
    (hc : IsMetric c) (hl : G.Loopless) (hs : Spans G Set.univ)
    (hm : G.Cheapest c) (hM : G.minimum c ≤ mu)
    (R : Rows I K ρ) (hnz : ∀ i, R.mark i ≠ 0) (hit : Y → ρ → Bool)
    (h₀ : ∀ y, hit y 0 = false)
    (hx : ∀ y i, hit y (R.mark i) = (hit y (R.left i) ^^ hit y (R.right i)))
    (he : ∀ y v, Even (mdeg (G.used (R.read (hit y))) v))
    (hp : Projection R hit) :
    ∃ (v : Fin n) (w : (⊤ : SimpleGraph (Fin n)).Walk v v),
      w.IsHamiltonianCycle ∧ tourCost c w ≤
        p*G.physical c + (2-3*p)*G.minimum c + mu*(p-pHat) := by
  obtain ⟨y, hy⟩ := hp (G.weight c R) (G.off_ordinary c hc R) (G.off_support c R)
  obtain ⟨v, w, hw, hwc⟩ := G.tour_of_choice c hn hc hl hs _ (he y)
  refine ⟨v, w, hw, hwc.trans (price_bound (G.two_minimum_le c hc hm) hM ?_)⟩
  rw [G.score_eq c R (hit y) (h₀ y) (hx y)]
  exact le_trans (mul_le_mul_of_nonneg_left (G.total_le c hc hm R hnz)
    (by norm_num [pHat])) hy


section CycleSums

/-- Modulo two the degree contributions add under symmetric difference.
All indexing is on the occurrences, so parallel copies remain distinguishable. -/
theorem degree_chosen (label : I → Edge n) (f : I → Bool) (v : Fin n) :
    mdeg (copies (chosen f) label) v =
      ∑ i, if f i then (if v ∈ label i then 1 else 0) else 0 := by
  rw [mdeg, copies, Multiset.filter_map, Multiset.card_map, ← Finset.filter_val,
    ← Finset.card_def, chosen, ← sum_filter, sum_boole, Nat.cast_id]
  rfl

theorem degree_xor (label : I → Edge n) (f g : I → Bool) (v : Fin n) :
    mdeg (copies (chosen f) label) v + mdeg (copies (chosen g) label) v =
      mdeg (copies (chosen (fun i => f i ^^ g i)) label) v +
      2 * mdeg (copies (chosen (fun i => f i && g i)) label) v := by
  simp only [degree_chosen, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  cases f i <;> cases g i <;> by_cases h : v ∈ label i <;> simp [h]

omit [DecidableEq ρ] [Fintype ρ] [Zero ρ] in
theorem Groups.even_xor (G : Groups n I K) (R : Rows I K ρ)
    {f g : ρ → Bool} {v : Fin n}
    (hf : Even (mdeg (G.used (R.read f)) v))
    (hg : Even (mdeg (G.used (R.read g)) v)) :
    Even (mdeg (G.used (R.read (fun r => f r ^^ g r))) v) := by
  have hl := degree_xor G.left (R.read f).left (R.read g).left v
  have hr := degree_xor G.right (R.read f).right (R.read g).right v
  have hk := degree_xor G.extra (R.read f).extra (R.read g).extra v
  simp only [used, Rows.read, mdeg_add, Nat.even_iff] at hf hg hl hr hk ⊢
  omega

variable {J : Type}

/-- Each coordinate indexes one fundamental cycle. Summation mod 2 makes
repeated coordinates harmless. -/
def mask (column : J → ρ → Bool) : List J → ρ → Bool
  | [] => fun _ => false
  | j :: l => fun r => column j r ^^ mask column l r

omit [DecidableEq ρ] [Fintype ρ] [Zero ρ] in
theorem Groups.even_mask (G : Groups n I K) (R : Rows I K ρ)
    (column : J → ρ → Bool) (hc : ∀ j v, Even (mdeg (G.used (R.read (column j))) v))
    (l : List J) (v : Fin n) : Even (mdeg (G.used (R.read (mask column l))) v) := by
  induction l with
  | nil =>
    simp [mask, Rows.read, used, mdeg_add, degree_chosen]
  | cons j l ih => exact G.even_xor R (hc j v) ih

omit [DecidableEq ρ] [Fintype ρ] in
theorem mask_zero (column : J → ρ → Bool) (h : ∀ j, column j 0 = false)
    (l : List J) : mask column l 0 = false := by
  induction l <;> simp_all [mask]

omit [Fintype I] [Fintype K] [DecidableEq ρ] [Fintype ρ] [Zero ρ] in
theorem mask_mark (R : Rows I K ρ) (column : J → ρ → Bool)
    (h : ∀ j i, column j (R.mark i) = (column j (R.left i) ^^ column j (R.right i)))
    (l : List J) (i : I) :
    mask column l (R.mark i) =
      (mask column l (R.left i) ^^ mask column l (R.right i)) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [mask, h, ih]
    cases column j (R.left i) <;> cases column j (R.right i) <;>
      cases mask column l (R.left i) <;> cases mask column l (R.right i) <;> rfl

omit [Fintype I] [Fintype K] [DecidableEq ρ] [Fintype ρ] in
theorem marks_ne_zero (R : Rows I K ρ) (column : J → ρ → Bool)
    (h₀ : ∀ j, column j 0 = false)
    (hx : ∀ j i, column j (R.mark i) = (column j (R.left i) ^^ column j (R.right i)))
    (hs : ∀ i, ∃ j, column j (R.left i) ≠ column j (R.right i))
    (i : I) : R.mark i ≠ 0 := by
  obtain ⟨j, hj⟩ := hs i
  intro h
  have ht := hx j i
  rw [h, h₀] at ht
  cases h1 : column j (R.left i) <;> cases h2 : column j (R.right i) <;>
    simp [h1, h2] at hj ht

end CycleSums

section Deletion

variable {V J : Type}

/-- Before identifying the twins the distinguished tree consists of one
edge per group and one extra edge (index none). A group chord has index
partner i. Endpoints are listed in an arbitrary order. -/
structure Basis (V I J : Type) where
  tree : Option I → V × V
  chord : J → V × V
  partner : I → J

def Across (p : V × V) (x y : V) : Prop :=
  p = (x,y) ∨ p = (y,x)

def Basis.survives (B : Basis V I J) (i : I) (x y : V) : Prop :=
  (∃ t, t ≠ some i ∧ Across (B.tree t) x y) ∨
  (∃ j, j ≠ B.partner i ∧ Across (B.chord j) x y)

def Basis.Deletable (B : Basis V I J) : Prop :=
  ∀ i x y, Relation.ReflTransGen (B.survives i) x y

/-- A tree row at column j says that chord j crosses the cut obtained by
deleting the tree edge. The row of a chord is its unit vector. -/
def Basis.Fundamental (B : Basis V I J) (R : Rows I K ρ) (column : J → ρ → Bool) : Prop :=
  (∀ i, ∃ side : V → Bool,
    side (B.tree (some i)).1 ≠ side (B.tree (some i)).2 ∧
    (∀ t, t ≠ some i → side (B.tree t).1 = side (B.tree t).2) ∧
    ∀ j, column j (R.left i) = (side (B.chord j).1 ^^ side (B.chord j).2)) ∧
  (∀ i j, column j (R.right i) = true ↔ j = B.partner i)

theorem crossed_on_walk {adj : V → V → Prop} {x y : V} (side : V → Bool)
    (walk : Relation.ReflTransGen adj x y) (h : side x ≠ side y) :
    ∃ u v, adj u v ∧ side u ≠ side v := by
  induction walk with
  | refl => exact False.elim (h rfl)
  | @tail u v _ edge ih =>
    by_cases he : side u = side v
    · exact ih (fun eq => h (eq.trans he))
    · exact ⟨u, v, edge, he⟩

theorem Across.separates {p : V × V} {x y : V} {side : V → Bool} (a : Across p x y)
    (h : side x ≠ side y) : side p.1 ≠ side p.2 := by
  rcases a with rfl | rfl
  · exact h
  · exact Ne.symm h

omit [Fintype I] [Fintype K] [DecidableEq ρ] [Fintype ρ] [Zero ρ] in
theorem Basis.separates (B : Basis V I J) (R : Rows I K ρ) (column : J → ρ → Bool)
    (hd : B.Deletable) (hf : B.Fundamental R column) (i : I) :
    ∃ j, column j (R.left i) ≠ column j (R.right i) := by
  obtain ⟨side, hsplit, ht, hl⟩ := hf.1 i
  obtain ⟨x, y, hadj, hxy⟩ := crossed_on_walk side (hd i _ _) hsplit
  rcases hadj with ⟨t, hti, ha⟩ | ⟨j, hj, ha⟩
  · exact False.elim (ha.separates hxy (ht t hti))
  have hch := ha.separates hxy
  have hr : column j (R.right i) ≠ true := fun h => hj ((hf.2 i j).mp h)
  refine ⟨j, ?_⟩
  rw [hl]
  cases a : side (B.chord j).1 <;> cases b : side (B.chord j).2 <;>
    simp [a, b] at hch ⊢ <;> simpa using hr

end Deletion

section Density

/-- Rational version of the signed projection in Theorem 13.1 (`sig:projection`). -/
def ProjectionRat (R : Rows I K ρ) (hit : Y → ρ → Bool) : Prop :=
  ∀ w : ρ → ℚ, (∀ r, ¬ R.Ordinary r → 0 ≤ w r) →
    (∀ r, ¬ R.Ordinary r → (∀ i, R.mark i ≠ r) → w r = 0) →
    ∃ y, (5453406 : ℚ) / 10000000 * (∑ r ∈ univ.erase 0, w r) ≤
      ∑ r ∈ univ.erase 0, if hit y r then w r else 0

theorem lower_rational (w δ : ℝ) (hδ : 0 < δ) :
    ∃ q : ℚ, w - δ ≤ q ∧ (q : ℝ) ≤ w ∧ (0 ≤ w → 0 ≤ q) ∧ (w = 0 → q = 0) := by
  rcases lt_trichotomy w 0 with h | h | h
  · obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (sub_lt_self w hδ)
    exact ⟨q, hq.le, hq'.le, fun hw => False.elim (h.not_ge hw),
      fun hw => False.elim (h.ne hw)⟩
  · exact ⟨0, by simp [h, hδ.le], by simp [h], fun _ => le_rfl, fun _ => rfl⟩
  · obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (max_lt (sub_lt_self w hδ) h)
    have hq0 := (le_max_right (w-δ) 0).trans_lt hq
    exact ⟨q, (le_max_left _ _).trans hq.le, hq'.le, fun _ => by exact_mod_cast hq0.le,
      fun hw => False.elim (h.ne hw.symm)⟩

omit [Fintype I] [Fintype K] in
theorem ProjectionRat.real {R : Rows I K ρ} {hit : Y → ρ → Bool}
    (hp : ProjectionRat R hit) : Projection R hit := by
  classical
  intro w hw hz
  let S := (univ : Finset ρ).erase 0
  let val (f : ρ → Bool) := ∑ r ∈ S, w r * bit (f r)
  let A := univ.filter (fun f : ρ → Bool => ∃ y, hit y = f)
  have hA : ∀ y, hit y ∈ A := fun y => mem_filter.mpr ⟨mem_univ _, y, rfl⟩
  obtain ⟨y₀, _⟩ := hp (fun _ => 0) (fun _ _ => le_rfl) (fun _ _ _ => rfl)
  obtain ⟨f, hf, hmax⟩ := A.exists_max_image val ⟨_, hA y₀⟩
  obtain ⟨y, rfl⟩ := (mem_filter.mp hf).2
  refine ⟨y, ?_⟩
  change pHat * (∑ r ∈ S, w r) ≤ val (hit y)
  by_contra! bad
  let d := pHat * (∑ r ∈ S, w r) - val (hit y)
  have hd : 0 < d := sub_pos.mpr bad
  let δ := d / ((S.card : ℝ) + 1)
  have hN : 0 < (S.card : ℝ) + 1 := by positivity
  have hδ : 0 < δ := div_pos hd hN
  have hgap : S.card * δ < d := by
    have hh : ((S.card : ℝ) + 1) * δ = d := mul_div_cancel₀ _ hN.ne'
    linarith only [hh, hδ]
  choose q hq using fun r => lower_rational (w r) δ hδ
  obtain ⟨z, hz'⟩ := hp q (fun r hr => (hq r).2.2.1 (hw r hr))
    (fun r hr hm => (hq r).2.2.2 (hz r hr hm))
  have hreal : pHat * (∑ r ∈ S, (q r : ℝ)) ≤
      ∑ r ∈ S, (if hit z r then (q r : ℝ) else 0) := by
    have hp' : pHat = (5453406 : ℝ) / 10000000 := by norm_num [pHat]
    rw [hp']
    unfold S
    have hm := (Rat.cast_le (K := ℝ)).mpr hz'
    push_cast at hm
    simpa only [apply_ite, Rat.cast_zero] using hm
  have hb : (∑ r ∈ S, (if hit z r then (q r : ℝ) else 0)) ≤ val (hit z) := by
    apply sum_le_sum
    intro r _
    cases ht : hit z r <;> simp [bit, (hq r).2.1]
  have hqsum := sum_le_sum (s := S) (fun r _ => (hq r).1)
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at hqsum
  have hpaid := hreal.trans (hb.trans (hmax _ (hA z)))
  have hfree : 0 ≤ (S.card : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hδ.le
  unfold d at hgap
  unfold pHat at hpaid hgap
  linarith only [hgap, hqsum, hpaid, hfree]

end Density

/-- The normalized price bound for the cover. Each column must be an even
subgraph after identifying the twins. Only individual columns are checked,
since symmetric difference preserves parity. Deletability and the fundamental
cuts supply nonzero mark rows. The projection input uses rational weights. -/
theorem Groups.tour_of_cycles {V J : Type} (G : Groups n I K)
    (hn : 3 ≤ n) (hc : IsMetric c) (hl : G.Loopless) (hs : Spans G Set.univ)
    (hm : G.Cheapest c) (hM : G.minimum c ≤ mu)
    (B : Basis V I J) (R : Rows I K ρ) (column : J → ρ → Bool)
    (hd : B.Deletable) (hf : B.Fundamental R column)
    (h₀ : ∀ j, column j 0 = false)
    (hx : ∀ j i, column j (R.mark i) = (column j (R.left i) ^^ column j (R.right i)))
    (he : ∀ j v, Even (mdeg (G.used (R.read (column j))) v))
    (hp : ProjectionRat R (mask column))
    {lp : ℝ} (hcost : p*G.physical c + (2-3*p)*G.minimum c ≤ lp) :
    ∃ (v : Fin n) (w : (⊤ : SimpleGraph (Fin n)).Walk v v),
      w.IsHamiltonianCycle ∧ tourCost c w ≤ lp + mu*(p-pHat) := by
  have hz := marks_ne_zero R column h₀ hx (B.separates R column hd hf)
  obtain ⟨v, w, hw, h⟩ := G.tour_of_projection c hn hc hl hs hm hM R hz (mask column)
    (mask_zero column h₀) (mask_mark R column hx) (G.even_mask R column he) hp.real
  exact ⟨v, w, hw, h.trans (add_le_add_left hcost _)⟩


/-! ## The wall argument for deletion

A retained level records the child containing each city. Index none means
exterior. At a strict ancestor of the deleted group we keep the wall containing
the owner. At the owner either endpoint of the deleted virtual edge can serve
as the wall. The local hypotheses below only use the required adjacencies.
-/

section Walls

variable {V D : Type}

/-- A retained level. The graph on children is specified by its oriented
adjacency relation, with both orientations present for an undirected tree. -/
structure Level (V D : Type) where
  part : V → Option D
  point : D → V
  located : ∀ d, part (point d) = some d
  adj : D → D → Prop

namespace Level

def exterior (L : Level V D) : Set V := {x | L.part x = none}

def beyond (L : Level V D) (wall : D) : Set V := {x | L.part x ≠ some wall}

/-- A nonempty union of components of the virtual tree minus the wall. -/
def Inner (L : Level V D) (wall : D) (W : Set D) : Prop :=
  W.Nonempty ∧ wall ∉ W ∧ ∀ d ∈ W, ∀ e, L.adj d e → e ≠ wall → e ∈ W

/-- A realized entering copy may be a single edge or the path realizing an
auxiliary arc. Its tail is either exterior or in a different nonwall child. -/
def WallTest (L : Level V D) (R : V → V → Prop) (wall : D) : Prop :=
  ∀ W : Set D, L.Inner wall W →
    ∃ d ∈ W, ∃ x y, L.part x = some d ∧ R x y ∧
      (L.part y = none ∨ ∃ e, L.part y = some e ∧ e ≠ wall ∧ e ∉ W)

/-- At the owner a full test supplies a connection to the exterior. -/
def FullTest (L : Level V D) (R : V → V → Prop) : Prop :=
  ∃ d x y, L.part x = some d ∧ R x y ∧ L.part y = none

/-- Ordinary children and their virtual links survive off the wall. -/
def Intact (L : Level V D) (R : V → V → Prop) (wall : D) : Prop :=
  (∀ d, d ≠ wall → ∀ x, L.part x = some d → R (L.point d) x) ∧
  (∀ d e, d ≠ wall → e ≠ wall → L.adj d e → R (L.point d) (L.point e))

/-- If all exterior vertices already communicate with the twin, a failed
descent would exhibit a nonempty inner receiving no usable entering copy. -/
theorem descend {R : V → V → Prop} (hR : Equivalence R) (r : V)
    (L : Level V D) (wall : D) (hI : L.Intact R wall) (hT : L.WallTest R wall)
    (hout : ∀ x ∈ L.exterior, R r x) : ∀ x ∈ L.beyond wall, R r x := by
  classical
  let W : Set D := {d | d ≠ wall ∧ ¬R r (L.point d)}
  have off : ∀ d, d ≠ wall → d ∉ W → R r (L.point d) := by
    intro d hd hn
    by_contra hb
    exact hn ⟨hd, hb⟩
  have empty : ¬W.Nonempty := by
    intro hw
    have hinner : L.Inner wall W := by
      refine ⟨hw, fun h => h.1 rfl, ?_⟩
      intro d hd e ha he
      exact ⟨he, fun hr => hd.2 (hR.trans hr (hR.symm (hI.2 d e hd.1 he ha)))⟩
    obtain ⟨d, hd, x, y, hx, hxy, hy⟩ := hT W hinner
    have hr : R r y := by
      rcases hy with he | ⟨e, he, hen, hew⟩
      · exact hout y he
      · exact hR.trans (off e hen hew) (hI.1 e hen y he)
    exact hd.2 (hR.trans hr (hR.symm (hR.trans (hI.1 d hd.1 x hx) hxy)))
  intro x hx
  cases he : L.part x with
  | none => exact hout x he
  | some d =>
    have hd : d ≠ wall := fun h => hx (he.trans (congrArg some h))
    exact hR.trans (off d hd (fun hh => empty ⟨d, hh⟩)) (hI.1 d hd x he)

/-- At the owner all child interiors survive, with at most one virtual edge
missing. The full test makes at least one child accessible. -/
structure Owner (L : Level V D) (R : V → V → Prop) (a b : D) : Prop where
  connected : ∀ d e, Relation.ReflTransGen L.adj d e
  children : ∀ d x, L.part x = some d → R (L.point d) x
  survive : ∀ d e, L.adj d e → ¬(d = a ∧ e = b ∨ d = b ∧ e = a) →
    R (L.point d) (L.point e)
  full : L.FullTest R
  left : L.WallTest R a
  right : L.WallTest R b

theorem finish {R : V → V → Prop} (hR : Equivalence R) (r : V)
    (L : Level V D) {a b : D} (h : L.Owner R a b) (hout : ∀ x ∈ L.exterior, R r x) :
    ∀ x, R r x := by
  classical
  obtain ⟨d, x, y, hx, hxy, hy⟩ := h.full
  have hd := hR.trans (hout y hy) (hR.symm (hR.trans (h.children d x hx) hxy))
  have reach : R r (L.point a) ∨ R r (L.point b) := by
    by_contra hnone
    have transfer : ∀ e, Relation.ReflTransGen L.adj d e → R r (L.point e) := by
      intro e path
      induction path with
      | refl => exact hd
      | @tail u v _ edge ih =>
        apply hR.trans ih
        apply h.survive _ _ edge
        rintro (⟨hua, _⟩ | ⟨hub, _⟩)
        · exact hnone (.inl (hua ▸ ih))
        · exact hnone (.inr (hub ▸ ih))
    exact hnone (.inl (transfer a (h.connected d a)))
  obtain ⟨wall, hw, hi, ht⟩ :
      ∃ wall, R r (L.point wall) ∧ L.Intact R wall ∧ L.WallTest R wall := by
    rcases reach with ha | hb
    · refine ⟨a, ha, ⟨fun j _ => h.children j, ?_⟩, h.left⟩
      intro j k hj hk edge
      exact h.survive j k edge (fun hbad => hbad.elim (fun u => hj u.1) (fun u => hk u.2))
    · refine ⟨b, hb, ⟨fun j _ => h.children j, ?_⟩, h.right⟩
      intro j k hj hk edge
      exact h.survive j k edge (fun hbad => hbad.elim (fun u => hk u.2) (fun u => hj u.1))
  intro z
  by_cases hz : L.part z = some wall
  · exact hR.trans hw (h.children wall z hz)
  · exact descend hR r L wall hi ht hout z hz

end Level

/-- The chain of retained ancestors from the singleton exterior at the root
down to the exterior of the owner. Different levels can have different types
of children. -/
inductive Descent (R : V → V → Prop) (r : V) : Set V → Prop where
  | root : Descent R r {r}
  | step {D : Type} (L : Level V D) (wall : D) (prev : Descent R r L.exterior)
      (intact : L.Intact R wall) (test : L.WallTest R wall) : Descent R r (L.beyond wall)

theorem Descent.sound {R : V → V → Prop} {r : V} {U : Set V}
    (h : Descent R r U) (hR : Equivalence R) : ∀ x ∈ U, R r x := by
  induction h with
  | root =>
    intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    exact hR.refl r
  | step L wall _ intact test ih => exact L.descend hR r wall intact test ih

/-- An auxiliary through a wall is usable as soon as one split side is
intact and both opposite cells reach both sides of that very split. -/
theorem auxiliary_connects {R : V → V → Prop} (hR : Equivalence R) {x y : V}
    (side : Bool → Set V)
    (hx : ∀ b, ∃ a ∈ side b, R x a) (hy : ∀ b, ∃ a ∈ side b, R y a)
    (hs : ∃ b, ∀ u ∈ side b, ∀ v ∈ side b, R u v) : R x y := by
  obtain ⟨b, h⟩ := hs
  obtain ⟨u, hu, hxu⟩ := hx b
  obtain ⟨v, hv, hyv⟩ := hy b
  exact hR.trans hxu (hR.trans (h u hu v hv) (hR.symm hyv))

end Walls

section WallDeletion

variable {V I J : Type}

def Basis.reaches (B : Basis V I J) (i : I) := Relation.ReflTransGen (B.survives i)

theorem Basis.equivalence (B : Basis V I J) (i : I) : Equivalence (B.reaches i) := by
  have sym : ∀ {a b}, B.survives i a b → B.survives i b a := by
    rintro a b (⟨t, ht, ha⟩ | ⟨j, hj, ha⟩)
    · exact .inl ⟨t, ht, Or.symm ha⟩
    · exact .inr ⟨j, hj, Or.symm ha⟩
  refine ⟨fun _ => .refl, ?_, fun hab hbc => Relation.ReflTransGen.trans hab hbc⟩
  intro a b h
  unfold reaches at h ⊢
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact .head (sym step) ih

/-- Local hypotheses for Lemma 7.2 (`cov:deletion`). All wall and full
tests refer to realized physical paths. No global connectivity after deletion
is required by this certificate. -/
def Basis.WallCertificate (B : Basis V I J) (r : V) : Prop :=
  ∀ i, ∃ (D : Type) (L : Level V D) (a b : D),
    Descent (B.reaches i) r L.exterior ∧ L.Owner (B.reaches i) a b

theorem Basis.deletable_of_walls (B : Basis V I J) (r : V)
    (hw : B.WallCertificate r) : B.Deletable := by
  intro i x y
  obtain ⟨D, L, a, b, chain, owner⟩ := hw i
  have hR := B.equivalence i
  have reach := L.finish hR r owner (chain.sound hR)
  exact hR.trans (hR.symm (reach x)) (reach y)

end WallDeletion

/-- End-to-end conversion from local, realized wall certificates and a
rational signed projection inequality. The LP solution and the individual
fundamental cycles are inputs to this statement. -/
theorem Groups.tour_of_walls {V J : Type} (G : Groups n I K)
    (hn : 3 ≤ n) (hc : IsMetric c) (hl : G.Loopless) (hs : Spans G Set.univ)
    (hm : G.Cheapest c) (hM : G.minimum c ≤ mu)
    (B : Basis V I J) (r : V) (R : Rows I K ρ) (column : J → ρ → Bool)
    (hw : B.WallCertificate r) (hf : B.Fundamental R column)
    (h₀ : ∀ j, column j 0 = false)
    (hx : ∀ j i, column j (R.mark i) = (column j (R.left i) ^^ column j (R.right i)))
    (he : ∀ j v, Even (mdeg (G.used (R.read (column j))) v))
    (hp : ProjectionRat R (mask column))
    {lp : ℝ} (hcost : p*G.physical c + (2-3*p)*G.minimum c ≤ lp) :
    ∃ (v : Fin n) (w : (⊤ : SimpleGraph (Fin n)).Walk v v),
      w.IsHamiltonianCycle ∧ tourCost c w ≤ lp + mu*(p-pHat) :=
  G.tour_of_cycles c hn hc hl hs hm hM B R column (B.deletable_of_walls r hw)
    hf h₀ hx he hp hcost

end Reservations.Cover
#print axioms Reservations.Cover.Groups.tour_of_walls
