import Mathlib.Tactic

/-!
# Price interval and deletion accounting

This file treats real costs at their original scale. Edge counts and cut
masses within a merge are unweighted. Each merge's contribution to a global
sum is multiplied by its price exactly once.

The final theorem is the numerical implication of the accounting in
Sections 4–6 and Appendix A. Its inputs are explicit in `PriceBudget`. In particular it does
not assume a lower bound on the sum of the selected price floors.
-/

noncomputable section
namespace RecursiveTSP

open Finset

namespace Price

/-- Equation (4), including the case of just the root cell. -/
theorem cut_defect {cross internal high cells excess : ℝ}
    (count : 2 * cross = 2 * (cells - 1) + excess)
    (partition : high = cross + internal) :
    high - (cells - 1) = excess / 2 + internal := by
  linarith

/-- Finite averaging for the ordinary-shift variant of (5). The weights are the lengths of
the shift subintervals, and the values are midpoint grid defects. -/
theorem choose_shift {ι : Type*} (I : Finset ι) (weight H : ι → ℝ) (Δ : ℝ)
    (hweight : ∀ i ∈ I, 0 < weight i)
    (htotal : ∑ i ∈ I, weight i = 0.0046)
    (hmean : ∑ i ∈ I, weight i * H i ≤ 1.0046 * Δ) :
    ∃ i ∈ I, 0.0046 * H i ≤ 1.0046 * Δ := by
  have hI : I.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at htotal
    norm_num at htotal
  by_contra! h
  have hg : (∑ i ∈ I, weight i * (1.0046 * Δ)) <
      ∑ i ∈ I, weight i * (0.0046 * H i) :=
    sum_lt_sum_of_nonempty hI (fun i hi => mul_lt_mul_of_pos_left (h i hi) (hweight i hi))
  rw [← sum_mul, htotal] at hg
  simp_rw [mul_left_comm _ (0.0046 : ℝ) (H _)] at hg
  rw [← mul_sum] at hg
  linarith

/-- (6). The index is the set of positive cost MST purchases. -/
theorem merge_credits {ι : Type*} (I : Finset ι) (s c : ι → ℝ)
    (hlo : ∀ i ∈ I, s i ≤ c i) (hhi : ∀ i ∈ I, c i ≤ 1.0046 * s i) :
    (∑ i ∈ I, c i) / 1.0046 ≤ ∑ i ∈ I, s i ∧ (∑ i ∈ I, s i) ≤ ∑ i ∈ I, c i := by
  refine ⟨?_, sum_le_sum hlo⟩
  have h := sum_le_sum hhi
  rw [← mul_sum] at h
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 1.0046), mul_comm _ (1.0046 : ℝ)]
  exact h

/-- The charge used by the exterior test. -/
def phi (v : ℝ) : ℝ := if v ≤ 0.2 then v / 2 else v + min v 2

theorem phi_small {v : ℝ} (hv : v ≤ 0.2) : phi v = v / 2 :=
  ite_eq_left hv

theorem phi_le {v : ℝ} (hv : 0 ≤ v) : phi v ≤ 2 * v := by
  unfold phi
  split
  · linarith
  · linarith [min_le_left v (2 : ℝ)]

theorem phi_incidence {v : ℝ} (hv : 0 ≤ v) : phi v + (2 + v) ≤ 2 * v + 4 := by
  unfold phi
  split
  · linarith
  · linarith [min_le_right v (2 : ℝ)]

theorem discard_charges {v : ℝ} (hv : 58 ≤ v) :
    2 + v ≤ 1.035 * v ∧ phi v + (2 + v) ≤ 2.07 * v := by
  have h := phi_incidence (show 0 ≤ v by linarith)
  constructor <;> linarith

/-- Lemma 4.1, converting the conditional credit estimate for one
root-free region to a bound on capped exterior mass. -/
theorem exterior_charge {e A q : ℝ} (hq : 0 ≤ q)
    (hc : A ≤ 2 + e)
    (ht : e < 2 → (1 - e / 2) * (A - e / 2) ≤ 9 * (3 + e) * q) :
    A ≤ 32 * q + phi e := by
  by_cases h : e ≤ 0.2
  · rw [phi_small h]
    by_cases hA : A ≤ e / 2
    · linarith
    have h1 := mul_le_mul_of_nonneg_right
      (show (0.9 : ℝ) ≤ 1 - e / 2 by linarith) (show 0 ≤ A - e / 2 by linarith)
    have h2 := mul_le_mul_of_nonneg_right (show 9 * (3 + e) ≤ (28.8 : ℝ) by linarith) hq
    linarith [ht (by linarith)]
  unfold phi
  rw [ite_eq_right h]
  by_cases h2 : e < 2
  · rw [min_eq_left h2.le]
    have h1 := ht h2
    have h3 : A - 2 * e ≤ 32 * q := by
      by_contra! hbad
      have hProd := mul_lt_mul_of_pos_left hbad (show 0 < 9 * (3 + e) by linarith)
      have haux := mul_nonneg (show 0 ≤ 25 * e - 5 by linarith)
        (show 0 ≤ 2 + e - A by linarith)
      linarith [sq_nonneg (2 - e)]
    linarith
  · rw [min_eq_right (by linarith)]
    linarith

theorem root_charge {e A : ℝ} (hc : A ≤ 2 + e) : A ≤ 2.1 + phi e := by
  unfold phi
  split
  · linarith
  · have : 0 ≤ min e 2 := le_min (by linarith) (by norm_num)
    linarith

/-- One pair chosen by (13). The variable `e` is the sum of
the two endpoint excesses, and `b` omits the link to the mate. -/
structure Removal where
  s : ℝ
  z : ℝ
  b : ℝ
  e : ℝ
  hs : 0 ≤ s
  hz : 0 ≤ z
  hb : 0 ≤ b
  he : 0 ≤ e
  test : 0.006 * (1 + 2 * b + e / 2) ≤ 1 - z - b

namespace Removal
variable (p : Removal)
def rate : ℝ := 1 - p.z - p.b
def omega : ℝ := 1 + p.rate + 2 * p.b + p.e / 2
def W : ℝ := p.s * p.omega
def gain : ℝ := p.s * ((1 - 0.0046) * p.rate - 0.0046 * p.omega)
def fast : ℝ := if 0.2 ≤ p.rate then p.s else 0
def cutMass : ℝ := p.s * (4 + p.e - 2 * p.z)

/-- From the test (13) to the weight and eligibility form. -/
theorem eligible : 0.006 * p.omega ≤ 1.006 * p.rate := by
  unfold omega rate
  linarith only [p.test]

theorem omega_ge : 1 ≤ p.omega := by
  unfold omega rate
  linarith only [p.test, p.he, p.hb]

theorem cut_bounds : 2 * p.s ≤ p.cutMass ∧ p.cutMass ≤ 2 * p.W := by
  unfold cutMass W omega rate
  constructor
  · rw [mul_comm 2]
    apply mul_le_mul_of_nonneg_left _ p.hs
    linarith only [p.test, p.he, p.hb]
  · rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ p.hs
    linarith only [p.hb]

/-- (12), before summation. -/
theorem gain_weight : 0.0013448 * p.W ≤ 1.006 * p.gain := by
  unfold W gain
  rw [mul_left_comm, mul_left_comm (1.006 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ p.hs
  linarith only [p.eligible]

theorem gain_nonneg : 0 ≤ p.gain := by
  have hW : 0 ≤ p.W := mul_nonneg p.hs (by linarith only [p.omega_ge] : 0 ≤ p.omega)
  linarith only [hW, p.gain_weight]

theorem fast_bound : 0.1862 * p.fast ≤ p.gain + 0.0023 * (p.s * p.e) := by
  unfold fast
  split
  · rename_i h
    unfold gain
    rw [mul_comm (0.1862 : ℝ), mul_left_comm (0.0023 : ℝ), ← mul_add]
    apply mul_le_mul_of_nonneg_left _ p.hs
    unfold omega rate at *
    linarith only [h, p.hz]
  · have h := mul_nonneg p.hs p.he
    linarith only [h, p.gain_nonneg]

end Removal

/-- If a hypothetical slow removal lost this neighbor, the neighbor would
have offered an eligible fast removal. This is the local priority check
in the proof of (20). -/
theorem priority {z b e₁ e₂ : ℝ} (hz : 0 ≤ z) (hm : z + b ≤ 0.8)
    (h₁ : e₁ ≤ 0.2) (h₂ : e₂ ≤ 58) :
    0.2 ≤ 1 - z - b ∧ 0.006 * (1 + 2*b + (e₁+e₂)/2) ≤ 1 - z - b := by
  constructor <;> linarith

/-- The failure of (13) on an ordinary endpoint, i.e. (22). -/
theorem failed_test {z b l e₁ e₂ : ℝ}
    (hb : b ≤ l) (hl : l ≤ 0.013) (h₁ : e₁ ≤ 0.2) (h₂ : e₂ ≤ 58)
    (hfail : 1 - z - b < 0.006 * (1 + 2*b + (e₁+e₂)/2)) :
    1 - z < 0.006 + 1.012*l + 0.003*(e₁+e₂) ∧ 0.8 < z := by
  constructor <;> linarith

/-- A vertex of small excess cannot be incident with three heavy links. -/
theorem heavy_degree {k : ℕ} {e : ℝ} (h : 0.8 * k ≤ 2 + e) (he : e ≤ 0.2) : k ≤ 2 := by
  by_contra! hk
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast (show 3 ≤ k by omega)
  linarith

def alpha (e : ℝ) : ℝ := min 1 (e / 0.003)

theorem alpha_nonneg {e : ℝ} (he : 0 ≤ e) : 0 ≤ alpha e :=
  le_min (by norm_num) (by positivity)

theorem alpha_full {e : ℝ} (he : 0.003 ≤ e) : alpha e = 1 := by
  unfold alpha
  rw [min_eq_left]
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 0.003)]
  linarith

theorem alpha_partial {e : ℝ} (he : e ≤ 0.003) : 0.003 * alpha e = e := by
  unfold alpha
  rw [min_eq_right ((div_le_iff₀ (by norm_num : (0 : ℝ) < 0.003)).mpr (by linarith))]
  ring

/-- One assigned edge is lost if either endpoint fails the excess test
or the pair fails the union test. -/
def Lost (e f z : ℝ) : Prop :=
  0.003 < e ∨ 0.003 < f ∨ 0.017 < e + f + 2 * (1 - z)

theorem discard_edge {e f z l : ℝ} (he : 0 ≤ e) (hf : 0 ≤ f) (hl : 0 ≤ l)
    (hfail : 1 - z ≤ 0.006 + 1.012*l + 0.003*(e+f))
    (hlost : Lost e f z) :
    1 ≤ alpha e + alpha f + 404.8*l := by
  by_cases h : 0.003 < e
  · rw [alpha_full h.le]
    linarith only [alpha_nonneg hf, hl]
  by_cases h' : 0.003 < f
  · rw [alpha_full h'.le]
    linarith only [alpha_nonneg he, hl]
  have hu := (hlost.resolve_left h).resolve_left h'
  linarith only [hu, hfail, he, hf, alpha_partial (le_of_not_gt h), alpha_partial (le_of_not_gt h')]

/-- Two losses at a degree-two endpoint pay the missing-incidence
charge only once. The equality is the degree identity at that endpoint. -/
theorem discard_both {e f g z w l : ℝ} (he : 0 ≤ e) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hl : 0 ≤ l) (hdeg : z + w + l = 2 + e)
    (hz : 1 - z ≤ 0.006 + 1.012*l + 0.003*(e+f))
    (hw : 1 - w ≤ 0.006 + 1.012*l + 0.003*(e+g))
    (h₁ : Lost e f z) (h₂ : Lost e g w) :
    2 ≤ 2*alpha e + alpha f + alpha g + 404.8*l := by
  by_cases h : 0.003 < e
  · rw [alpha_full h.le]
    linarith only [alpha_nonneg hf, alpha_nonneg hg, hl]
  by_cases h' : 0.003 < f
  · rw [alpha_full h'.le]
    linarith only [discard_edge he hg hl hw h₂, alpha_nonneg he]
  by_cases h'' : 0.003 < g
  · rw [alpha_full h''.le]
    linarith only [discard_edge he hf hl hz h₁, alpha_nonneg he]
  have hu := (h₁.resolve_left h).resolve_left h'
  have hv := (h₂.resolve_left h).resolve_left h''
  linarith only [hu, hv, hdeg, hf, hg, hl, alpha_nonneg he,
    alpha_partial (le_of_not_gt h'), alpha_partial (le_of_not_gt h'')]

/-- A light bridge can be charged entirely to its deficit. -/
theorem discard_bridge {e f z : ℝ} (he : 0 ≤ e) (hf : 0 ≤ f) (h : Lost e f z) :
    0.017 ≤ 0.017 * (if 0.8 ≤ z then alpha e + alpha f else 0) + 2 * max (1-z) 0 := by
  split
  · by_cases h₁ : 0.003 < e
    · rw [alpha_full h₁.le]
      linarith only [alpha_nonneg hf, le_max_right (1-z) (0 : ℝ)]
    by_cases h₂ : 0.003 < f
    · rw [alpha_full h₂.le]
      linarith only [alpha_nonneg he, le_max_right (1-z) (0 : ℝ)]
    have hu := (h.resolve_left h₁).resolve_left h₂
    linarith only [hu, he, hf, le_max_left (1-z) (0 : ℝ),
      alpha_partial (le_of_not_gt h₁), alpha_partial (le_of_not_gt h₂)]
  · linarith [le_max_left (1-z) (0 : ℝ)]

/-- The two incidence budgets for discarded edges. -/
theorem endpoint_bound {k : ℕ} {e : ℝ} (he : 0 ≤ e) (h : 0.8 * k ≤ 2 + e) :
    k * alpha e ≤ if e ≤ 0.2 then 2 * (e / 0.003) else 14 * e := by
  split
  · rename_i h'
    have hdeg : (k : ℝ) ≤ 2 := by exact_mod_cast heavy_degree h h'
    exact mul_le_mul hdeg (min_le_right 1 (e / 0.003)) (alpha_nonneg he) (by norm_num)
  · have ha : alpha e ≤ 1 := min_le_left _ _
    have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith [mul_le_mul_of_nonneg_left ha hk]

theorem terminal_bound {k e : ℝ} (he : 0 ≤ e) (h : 1.6*k ≤ 2 + e) :
    k * min 1 e ≤ 2*e := by
  by_cases h' : e ≤ 1
  · rw [min_eq_right h']
    exact mul_le_mul_of_nonneg_right (by linarith) he
  · rw [min_eq_left (by linarith)]
    linarith

/-- One leaf or multiple leaves at the same articulation in (23). -/
theorem leaf_payment {j e m q : ℝ}
    (hj : j = 1 ∨ 2 ≤ j)
    (h₁ : 2*j - q ≤ m) (h₂ : q ≤ 2 + e) (h₃ : j = 1 → q - e ≤ m) :
    0.8*j ≤ m + (if e ≤ 0.2 then 0 else e) := by
  rcases hj with h | h
  · have h' := h₃ h
    split <;> linarith
  · split <;> linarith

/-- Unweighted local data in a single merge. The rank is the number of
MST purchases, including any ranks lost to removal. `kept` counts marked
adjacencies after the final root restriction. Use zero for the component
shortfall, bridge deficit and cyclic-block counts in an empty remainder.
`root` counts a root child (0 or 1), and `top` counts a merge equal to V.
The fields allowing an upper bound on a charge are inequalities so that
overestimates may be used. -/
structure Merge where
  s : ℝ
  hs : 0 ≤ s
  rank : ℕ
  kept : ℕ
  purchase : Fin rank → ℝ
  lo : ∀ i, s ≤ purchase i
  hi : ∀ i, purchase i ≤ 1.0046*s
  E₀ : ℝ
  E₁ : ℝ
  R : ℝ
  D : ℝ
  QO : ℝ
  QX : ℝ
  hE₀ : 0 ≤ E₀
  hE₁ : 0 ≤ E₁
  hR : 0 ≤ R
  hD : 0 ≤ D
  hQO : 0 ≤ QO
  hQX : 0 ≤ QX
  root : ℝ
  top : ℝ
  e : ℝ
  A : ℝ
  q : ℝ
  hq : 0 ≤ q
  hA : A ≤ 2 + e
  test : (root = 0 ∧ (e < 2 → (1 - e / 2) * (A - e / 2) ≤ 9 * (3 + e)*q)) ∨ root = 1
  c : ℝ
  bridge : ℝ
  hc : 0 ≤ c
  parts : c + bridge ≤ D/2
  exposed : ℝ
  forest : exposed ≤ R + c
  r : ℕ
  h : ℝ
  two_terminals : h ≤ QO + 2*(E₀ + E₁) + top
  leafY : ℝ
  block_tree : 0 < r → (r : ℝ) + 2 ≤ leafY
  incidence : 0.8*leafY ≤ 2 + D + 6*E₁ + exposed + (1000/13)*QX
  bridge_nonneg : 0 ≤ bridge
  rank_count : (rank : ℝ) - kept ≤ R + 2*root + 2*r + h + c +
    (2000/17)*bridge + (2000/3)*E₀ + 14*E₁ + 404.8*QO

namespace Merge
variable (u : Merge)

def mst : ℝ := ∑ i, u.purchase i
def credit : ℝ := u.rank * u.s
def Q : ℝ := u.QO + u.QX

theorem credit_bounds : u.credit ≤ u.mst ∧ u.mst ≤ 1.0046 * u.credit := by
  have h := merge_credits univ (fun _ => u.s) u.purchase
    (fun i _ => u.lo i) (fun i _ => u.hi i)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  refine ⟨h.2, ?_⟩
  rw [mul_comm (1.0046 : ℝ)]
  exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 1.0046)).mp h.1

theorem exterior : u.A ≤ 32*u.q + phi u.e + 2.1*u.root := by
  rcases u.test with ⟨hr, ht⟩ | hr
  · rw [hr, mul_zero, add_zero]
    exact exterior_charge u.hq u.hA ht
  · linarith only [hr, root_charge u.hA, u.hq]

theorem exposed_bound : u.exposed ≤ u.R + u.D / 2 := by
  linarith only [u.forest, u.parts, u.bridge_nonneg]

/-- Equation (23), exploiting the integrality of the positive shortfall. -/
theorem terminals : 0.4*u.r ≤ 1.5*u.D + 6*u.E₁ + u.R + (1000/13)*u.QX := by
  rcases Nat.eq_zero_or_pos u.r with hr | hr
  · rw [hr, Nat.cast_zero]
    linarith only [u.hD, u.hE₁, u.hR, u.hQX]
  · have h : (1 : ℝ) ≤ u.r := by exact_mod_cast hr
    linarith only [u.block_tree hr, u.incidence, u.exposed_bound, h]

theorem shortfall : (u.rank : ℝ) - u.kept ≤ 2*u.root + u.top + 6*u.R +
    67*u.D + 669*u.E₀ + 46*u.E₁ + 406*u.Q := by
  have hbridge : u.c + (2000/17)*u.bridge ≤ (1000/17)*u.D := by
    linarith only [u.parts, u.hc]
  unfold Q
  linarith only [u.rank_count, u.terminals, u.two_terminals, hbridge,
    u.hD, u.hE₀, u.hQO, u.hQX]

theorem price_loss : u.credit - u.s*u.kept ≤ 2*(u.s*u.root) + u.s*u.top +
    6*(u.s*u.R) + 67*(u.s*u.D) + 669*(u.s*u.E₀) + 46*(u.s*u.E₁) + 406*(u.s*u.Q) := by
  unfold credit
  linarith only [mul_le_mul_of_nonneg_left u.shortfall u.hs]

end Merge

/-- Sum a local quantity over all merges with multiplicity one and
weight equal to the merge price. -/
def total {n : ℕ} (u : Fin n → Merge) (f : Merge → ℝ) : ℝ :=
  ∑ i, (u i).s * f (u i)

theorem total_nonneg {n : ℕ} (u : Fin n → Merge) {f : Merge → ℝ}
    (hf : ∀ m : Merge, 0 ≤ f m) : 0 ≤ total u f :=
  sum_nonneg (fun i _ => mul_nonneg (u i).hs (hf (u i)))

theorem total_loss {n : ℕ} (u : Fin n → Merge) :
    (∑ i, (u i).credit) - total u (fun m => m.kept) ≤
    2*total u Merge.root + total u Merge.top + 6*total u Merge.R + 67*total u Merge.D +
    669*total u Merge.E₀ + 46*total u Merge.E₁ + 406*total u Merge.Q := by
  unfold total
  simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_le_sum (fun i _ => (u i).price_loss)

theorem total_exterior {n : ℕ} (u : Fin n → Merge) :
    total u Merge.A ≤ 32*total u Merge.q + total u (fun m => phi m.e) + 2.1*total u Merge.root := by
  unfold total
  simp only [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro i _
  linarith only [mul_le_mul_of_nonneg_left (u i).exterior (u i).hs]

end Price

open Price

/-- Inputs for the price-floor bound of Proposition 6.1. They record the
individual MST purchases and sites, the two uses of the threshold defect,
the exterior credit for each merge, and how missing incidences in the
residual graphs are paid. All global numbers are in the units of `L`.
The quantitative bounds on H, W, fast prices and Q are *derived* below.
The construction of these input data from a subtour solution is separate. -/
structure Accounts (L floor : ℝ) where
  hL : 0 ≤ L
  n : ℕ
  m : ℕ
  u : Fin n → Merge
  p : Fin m → Removal
  H : ℝ
  S₀ : ℝ
  Edis : ℝ
  Mplus : ℝ
  G : ℝ
  missed : ℝ
  hS₀ : 0 ≤ S₀
  hEdis : 0 ≤ Edis
  hMplus : 0 ≤ Mplus
  roots : total u Merge.root ≤ S₀
  tops : total u Merge.top ≤ S₀
  removed : total u Merge.R ≤ (∑ i, (p i).cutMass) + 1.035*Edis
  missing : total u Merge.D ≤ G + Mplus + total u Merge.R
  incidences : total u Merge.Q ≤ total u Merge.A + Mplus + missed
  charge : total u (fun v => phi v.e) + missed ≤
    total u Merge.E₀/2 + 2*total u Merge.E₁ +
      2.07*((∑ i, (p i).s * (p i).e) + Edis) + 8*(∑ i, (p i).fast)
  marked : total u (fun v => v.kept) ≤ floor

/-- The accounting after the two defect bounds have been established. -/
structure Ledger (L floor : ℝ) extends Accounts L floor where
  lower_defect : total u Merge.E₀ + total u Merge.E₁ + (∑ i, (p i).s * (p i).e)
    + Edis + Mplus + 2*S₀ ≤ 2*H
  upper_defect : G + Mplus ≤ 2*H

/-- The ledger together with the price-grid inequality. -/
structure PriceData (L floor : ℝ) extends Ledger L floor where
  grid : 0.0046*H ≤ 1.0046 * (L - (∑ i, (u i).mst))

/-- The three independent insufficient-saving tests. -/
structure PriceBudget (L floor : ℝ) extends PriceData L floor where
  mst : L - (∑ i, (u i).mst) ≤ 0.000000100001 * L
  exterior : total u Merge.q ≤ 0.000000100001 * L
  recursive : (∑ i, (p i).gain) ≤ 0.000000100001 * L

namespace PriceBudget

variable {L floor : ℝ} (b : PriceBudget L floor)

theorem Erem_nonneg : 0 ≤ ∑ i, (b.p i).s * (b.p i).e :=
  sum_nonneg (fun i _ => mul_nonneg (b.p i).hs (b.p i).he)

theorem H_bound : b.H ≤ 0.00002184*L := by
  linarith only [b.hL, b.mst, b.grid]

theorem W_bound : (∑ i, (b.p i).W) ≤ 0.000075*L := by
  have h := sum_le_sum (s := univ) (fun i _ => (b.p i).gain_weight)
  rw [← mul_sum, ← mul_sum] at h
  linarith only [h, b.recursive, b.hL]

theorem Nf_bound : (∑ i, (b.p i).fast) ≤ 0.00000108*L := by
  have h := sum_le_sum (s := univ) (fun i _ => (b.p i).fast_bound)
  rw [← mul_sum, sum_add_distrib, ← mul_sum] at h
  have hrem : (∑ i, (b.p i).s * (b.p i).e) ≤ 2*b.H := by
    linarith only [b.lower_defect, total_nonneg b.u Merge.hE₀, total_nonneg b.u Merge.hE₁,
      b.hEdis, b.hMplus, b.hS₀]
  linarith only [h, hrem, b.H_bound, b.recursive, b.hL]

/-- (18), with the sum of the actual removal weights. -/
theorem R_bound : total b.u Merge.R ≤ 2*(∑ i, (b.p i).W) + 1.035*b.Edis := by
  have h := sum_le_sum (s := univ) (fun i _ => (b.p i).cut_bounds.2)
  rw [← mul_sum] at h
  exact b.removed.trans (add_le_add_left h _)

theorem D_bound : total b.u Merge.D ≤ 2*b.H + total b.u Merge.R :=
  b.missing.trans (add_le_add_left b.upper_defect _)

/-- (9) with the exterior scores summed before rounding. -/
theorem A_bound : total b.u Merge.A ≤
    32*total b.u Merge.q + 2.1*b.S₀ + total b.u (fun v => phi v.e) := by
  linarith only [total_exterior b.u, b.roots]

/-- (21). -/
theorem Q_bound : total b.u Merge.Q ≤
    32*total b.u Merge.q + 8*(∑ i, (b.p i).fast) + 2.1*b.S₀ + b.Mplus +
    total b.u Merge.E₀/2 + 2*total b.u Merge.E₁ +
    2.07*((∑ i, (b.p i).s * (b.p i).e) + b.Edis) := by
  linarith only [b.incidences, b.charge, b.A_bound]

theorem credit_bound : L - (∑ i, (b.u i).credit) ≤ (0.000000100001 + 0.0046)*L := by
  have h := sum_le_sum (s := univ) (fun i _ => (b.u i).credit_bounds.2)
  rw [← mul_sum] at h
  linarith only [h, b.hL, b.mst]

theorem root_bound : b.S₀ ≤ b.H := by
  linarith only [b.lower_defect, total_nonneg b.u Merge.hE₀, total_nonneg b.u Merge.hE₁,
    b.Erem_nonneg, b.hEdis, b.hMplus]

theorem loss : L - floor ≤ (0.000000100001 + 0.0046)*L + 3*b.H +
    6*total b.u Merge.R + 67*total b.u Merge.D + 669*total b.u Merge.E₀ +
    46*total b.u Merge.E₁ + 406*total b.u Merge.Q := by
  linarith only [b.credit_bound, total_loss b.u, b.roots, b.tops, b.root_bound, b.marked]

/-- Charge each term to the *same* defect budget with coefficient ≤ 917.
This step uses that the four excess classes and the high mass are disjoint. -/
theorem common_budget :
    669*total b.u Merge.E₀ + 46*total b.u Merge.E₁ + 73*(1.035*b.Edis) +
      406*(2.1*b.S₀ + b.Mplus + total b.u Merge.E₀/2 + 2*total b.u Merge.E₁ +
        2.07*((∑ i, (b.p i).s * (b.p i).e) + b.Edis)) ≤ 1834*b.H := by
  linarith only [b.lower_defect, total_nonneg b.u Merge.hE₀, total_nonneg b.u Merge.hE₁,
    b.Erem_nonneg, b.hEdis, b.hMplus, b.hS₀]

theorem reduced_loss : L - floor ≤ (0.000000100001 + 0.0046)*L +
    1971*b.H + 146*(∑ i, (b.p i).W) +
    406*(32*total b.u Merge.q + 8*(∑ i, (b.p i).fast)) := by
  linarith only [b.loss, b.D_bound, b.R_bound, b.Q_bound, b.common_budget]

include b

/-- A slightly tighter figure obtained before rounding the loss to 0.064. -/
theorem loss_bound : L - floor ≤ 0.063403792993 * L := by
  linarith only [b.reduced_loss, b.H_bound, b.W_bound, b.Nf_bound, b.exterior]

theorem floor_bound : 0.936 * L ≤ floor := by
  linarith only [b.loss_bound, b.hL]

end PriceBudget

end RecursiveTSP
