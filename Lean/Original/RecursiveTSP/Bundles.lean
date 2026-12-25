import RecursiveTSP.Discount
import RecursiveTSP.Charges
import TSPGap.OJoin

/-!
# From marked bundles and local payment estimates to an expected join saving

The discount attached to a sample is averaged over its auxiliary coins.
All expectations in this file are finite sums over actual sets of graph edges.
-/
noncomputable section
namespace RecursiveTSP
open Finset TSPGap
variable {n : ℕ} {c x y : Sym2 (Fin n) → ℝ}

abbrev Labels (n : ℕ) := Finset (Sym2 (Fin n))

/-- Price and mass data used from the sibling construction. -/
structure Bundles (c x : Sym2 (Fin n) → ℝ) where
  family : Finset (Labels n)
  floor : Labels n → ℝ
  disjoint : (family : Set (Labels n)).PairwiseDisjoint id
  offDiag : ∀ h ∈ family, h ⊆ edgeFinset n
  floor_nn : ∀ h ∈ family, 0 ≤ floor h
  price : ∀ h ∈ family, ∀ e ∈ h, 0 < x e → floor h ≤ c e
  mass : ∀ h ∈ family, 0.9915 ≤ ∑ e ∈ h, x e

namespace Bundles
variable (B : Bundles c x)

def marked : Labels n := B.family.biUnion id
def floors : ℝ := ∑ h ∈ B.family, B.floor h
def paid : ℝ := ∑ e ∈ B.marked, c e * x e
def outside : ℝ := lpCost c x - B.paid

theorem subset : B.marked ⊆ edgeFinset n := by
  intro e he
  obtain ⟨h, hh, he⟩ := mem_biUnion.mp he
  exact B.offDiag h hh he

theorem paid_nonneg (hc : IsMetric c) (hx : x ∈ subtourLP n) :
    0 ≤ B.paid := sum_nonneg fun e _ => mul_nonneg (hc.nonneg e) (hx.1 e)

theorem paid_eq : B.paid = ∑ h ∈ B.family, ∑ e ∈ h, c e * x e :=
  sum_biUnion B.disjoint

theorem paid_ge (hx : x ∈ subtourLP n) : 0.9915 * B.floors ≤ B.paid := by
  rw [B.paid_eq, floors, mul_sum]
  refine sum_le_sum fun h hh => ?_
  calc
    _ ≤ (∑ e ∈ h, x e) * B.floor h :=
      mul_le_mul_of_nonneg_right (B.mass h hh) (B.floor_nn h hh)
    _ ≤ _ := by
      rw [sum_mul]
      refine sum_le_sum fun e he => ?_
      rw [mul_comm]
      rcases (hx.1 e).eq_or_lt with he0 | he0
      · simp [← he0]
      exact mul_le_mul_of_nonneg_right (B.price h hh e he he0) he0.le

theorem outside_eq : B.outside = ∑ e ∈ edgeFinset n \ B.marked, c e * x e := by
  rw [outside, paid, lpCost, ← sum_sdiff B.subset, add_sub_cancel_right]

theorem outside_nonneg (hc : IsMetric c) (hx : x ∈ subtourLP n) :
    0 ≤ B.outside := by
  rw [B.outside_eq]
  exact sum_nonneg fun e _ => mul_nonneg (hc.nonneg e) (hx.1 e)

theorem outside_le (hx : x ∈ subtourLP n) (hf : 0.936 * lpCost c x ≤ B.floors) :
    B.outside ≤ 0.071956 * lpCost c x := by
  unfold outside
  linarith [B.paid_ge hx]

end Bundles

/-- The chance of applying the discount, conditional on the actual tree.
The unconditional acceptance probability is fixed only on marked edges. -/
structure Acceptance (μ : TreeDist n y) (B : Bundles c x) where
  prob : Labels n → Sym2 (Fin n) → ℝ
  bounds : ∀ T e, 0 ≤ prob T e ∧ prob T e ≤ 1
  mean : ∀ e ∈ B.marked, μ.expect (fun T => prob T e) = 0.115

namespace Acceptance
variable {μ : TreeDist n y} {B : Bundles c x} (a : Acceptance μ B)

def discount (T : Labels n) (e : Sym2 (Fin n)) : ℝ :=
  if e ∈ B.marked then beta * x e * a.prob T e else 0

theorem discount_le (hx : x ∈ subtourLP n) (T : Labels n) (e : Sym2 (Fin n)) :
    a.discount T e ≤ beta * x e := by
  have h := mul_nonneg beta_pos.le (hx.1 e)
  unfold discount
  split
  · exact mul_le_of_le_one_right h (a.bounds T e).2
  · exact h

theorem expect_discount :
    μ.expect (fun T => lpCost c (a.discount T)) = beta * 0.115 * B.paid := by
  unfold lpCost
  rw [μ.expect_sum (edgeFinset n) (fun e T => c e * a.discount T e)]
  have heq (e : Sym2 (Fin n)) : μ.expect (fun T => c e * a.discount T e) =
      if e ∈ B.marked then beta * 0.115 * (c e * x e) else 0 := by
    by_cases he : e ∈ B.marked
    · simp only [discount, ite_eq_left he]
      rw [μ.expect_mul_left, μ.expect_mul_left, a.mean e he]
      ring
    · simp only [discount, ite_eq_right he, mul_zero, μ.expect_const]
  simp_rw [heq]
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr B.subset, ← mul_sum]
  rfl

end Acceptance

/-- Each marked bundle has two orientations at most. Deferred and one-sided
charges use the first alternative. Other pairs use the estimates of (28). -/
def TerminalEstimate (z : ℝ) : Prop :=
  z ≤ 0.67 ∨ Charges.TerminalCases z

theorem TerminalEstimate.le {z : ℝ} (h : TerminalEstimate z) : z ≤ 0.870 := by
  rcases h with h | h
  · linarith
  exact Charges.two_terminal_cost_le h

/-- The retained charge of an unmarked edge before adding the direct residual. -/
def UnmarkedEstimate (z : ℝ) : Prop :=
  z ≤ 0.63 ∨ ∃ w, Charges.TerminalCases w ∧ (1 - 0.003 - 0.00025) * z ≤ w

theorem UnmarkedEstimate.le {z : ℝ} (h : UnmarkedEstimate z) : z ≤ 0.8729 := by
  rcases h with h | ⟨w, hw, hz⟩
  · linarith
  linarith [Charges.two_terminal_cost_le hw]

/-- A charge decomposition for one dual price function per sampled tree.
The inputs here are the local estimates, before averaging the edge costs.
The nonterminal tests and terminal cases are spelled out in Charges.lean. -/
structure ChargeData {μ : TreeDist n y} {B : Bundles c x}
    (a : Acceptance μ B) (p : Labels n → Finset (Fin n) → ℝ) where
  overhead : ℝ
  normal : Labels n → ℝ
  unmarked : Sym2 (Fin n) → ℝ
  tests : Charges.NonterminalTests (lpCost c x) B.outside beta overhead
  localMarked : ∀ h ∈ B.family, TerminalEstimate (normal h)
  localUnmarked : ∀ e ∈ edgeFinset n \ B.marked, UnmarkedEstimate (unmarked e)
  cover : μ.expect (fun T => payment x (a.discount T) (p T)) ≤
    overhead +
    beta * 0.115 * (∑ h ∈ B.family, normal h * (∑ e ∈ h, c e * x e) / 0.9915) +
    beta * 0.115 * (∑ e ∈ edgeFinset n \ B.marked, unmarked e * (c e * x e)) +
    beta * (0.003 + 0.00025) * B.outside / (1 - 0.003 / 2)

namespace ChargeData
variable {μ : TreeDist n y} {B : Bundles c x}
  {a : Acceptance μ B} {p : Labels n → Finset (Fin n) → ℝ}
  (d : ChargeData a p)

theorem marked_le (hc : IsMetric c) (hx : x ∈ subtourLP n) :
    (∑ h ∈ B.family, d.normal h * (∑ e ∈ h, c e * x e) / 0.9915) ≤ 0.8775 * B.paid := by
  rw [B.paid_eq, mul_sum]
  refine sum_le_sum fun h hh => ?_
  have hn : 0 ≤ ∑ e ∈ h, c e * x e :=
    sum_nonneg fun e _ => mul_nonneg (hc.nonneg e) (hx.1 e)
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 0.9915)]
  linarith only [hn, mul_le_mul_of_nonneg_right (d.localMarked h hh).le hn]

theorem unmarked_le (hc : IsMetric c) (hx : x ∈ subtourLP n) :
    (∑ e ∈ edgeFinset n \ B.marked, d.unmarked e * (c e * x e)) ≤ 0.8729 * B.outside := by
  rw [B.outside_eq, mul_sum]
  exact sum_le_sum fun e he => mul_le_mul_of_nonneg_right (d.localUnmarked e he).le
    (mul_nonneg (hc.nonneg e) (hx.1 e))

include d in
theorem saving (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (hf : 0.936 * lpCost c x ≤ B.floors) :
    μ.expect (fun T => payment x (a.discount T) (p T)) + 1.01e-7 * lpCost c x ≤
      μ.expect (fun T => lpCost c (a.discount T)) := by
  have hL : 0 ≤ lpCost c x := sum_nonneg fun e _ => mul_nonneg (hc.nonneg e) (hx.1 e)
  have h0 := B.outside_le hx hf
  have hnn := B.outside_nonneg hc hx
  have ht := Charges.nonterminal_cost_le hL beta_pos.le h0 d.tests
  have hcover := d.cover
  have hm := d.marked_le hc hx
  have hu := d.unmarked_le hc hx
  have hid : B.outside = lpCost c x - B.paid := rfl
  rw [a.expect_discount]
  have hb : beta = 1/16002 := by norm_num [beta]
  rw [hb] at ht hcover ⊢
  rw [show (1 - 0.003 / 2 : ℝ) = 1997/2000 by norm_num, div_div_eq_mul_div] at hcover
  linarith only [hL,h0,hnn,ht,hcover,hm,hu,hid]

end ChargeData
end RecursiveTSP
