import RecursiveTSP.Retention

/-!
# From charges on individual shores to an expected dual payment

A group has at most two orientations. Its assigned price can depend on the
sampled tree T. An unmarked group also depends on an independent reference
tree R. Only a group carried by an edge of R may charge the edge.

The estimates below use the actual cut packing. Thus they apply even when
the multipliers and dual prices are dependent. The local hypotheses concern
individual cuts and the expected maximum for a *single* group.
-/

noncomputable section
namespace RecursiveTSP
open Finset TSPGap
variable {n : ℕ} {c x y r : Sym2 (Fin n) → ℝ}

open Retention

/-- The two orientations of an interface and their sample-dependent payments.
An absent orientation can use value zero. -/
structure ShorePair (n : ℕ) where
  left : Finset (Fin n)
  right : Finset (Fin n)
  one : Labels n → ℝ
  two : Labels n → ℝ
  one_nn : ∀ T, 0 ≤ one T
  two_nn : ∀ T, 0 ≤ two T

namespace ShorePair
variable (g : ShorePair n)

/-- Maximum payment over the two orientations. -/
def peak (T : Labels n) : ℝ := max (g.one T) (g.two T)

theorem peak_nn (T : Labels n) : 0 ≤ g.peak T := (g.one_nn T).trans (le_max_left _ _)

/-- Only shores that carry the entire interface can claim the payment.
Both orientations of a cut can receive a dual price. They share the same
multiplier and their prices count against the same edge capacity. -/
def bill (h T : Labels n) (S : Finset (Fin n)) : ℝ :=
  if h ⊆ cutEdges S then
    if S = g.left ∨ Sᶜ = g.left then g.one T
    else if S = g.right ∨ Sᶜ = g.right then g.two T else 0
  else 0

/-- Dual capacity charges the maximum of the two multipliers exactly once. -/
theorem edge_bound {p : Finset (Fin n) → ℝ} {O : Finset (Fin n)}
    (hp : CutPacking c O p) {e : Sym2 (Fin n)} (he : e ∈ edgeFinset n)
    {h : Labels n} (heh : e ∈ h) (T : Labels n) :
    (∑ S, p S * g.bill h T S) ≤ c e * g.peak T := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hp.capacity e he) (g.peak_nn T))
  rw [sum_mul]
  refine sum_le_sum fun S _ => ?_
  unfold bill
  by_cases hs : h ⊆ cutEdges S
  · rw [ite_eq_left hs, ite_eq_left (hs heh)]
    apply mul_le_mul_of_nonneg_left _ (hp.nonneg S)
    split
    · exact le_max_left _ _
    split
    · exact le_max_right _ _
    exact g.peak_nn T
  · rw [ite_eq_right hs, mul_zero]
    exact mul_nonneg (ite_nonneg (hp.nonneg S) le_rfl) (g.peak_nn T)

/-- The marked interface has LP mass at least 0.9915. -/
theorem bundle_bound {p : Finset (Fin n) → ℝ} {O : Finset (Fin n)}
    (hp : CutPacking c O p) (hx : x ∈ subtourLP n) {B : Bundles c x}
    {h : Labels n} (hh : h ∈ B.family) (T : Labels n) :
    (∑ S, p S * g.bill h T S) ≤ ((∑ e ∈ h, c e * x e) / 0.9915) * g.peak T := by
  let z := ∑ S, p S * g.bill h T S
  have hz : 0 ≤ z := by
    refine sum_nonneg fun S _ => mul_nonneg (hp.nonneg _) ?_
    unfold bill
    exact ite_nonneg (ite_nonneg (g.one_nn T) (ite_nonneg (g.two_nn T) le_rfl)) le_rfl
  have hbound : 0.9915 * z ≤ (∑ e ∈ h, c e * x e) * g.peak T := by
    refine (mul_le_mul_of_nonneg_right (B.mass h hh) hz).trans ?_
    rw [sum_mul, sum_mul]
    refine sum_le_sum fun e he => ?_
    rw [mul_comm (c e), mul_assoc]
    exact mul_le_mul_of_nonneg_left (g.edge_bound hp (B.offDiag h hh he) he T) (hx.1 e)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 0.9915), mul_comm]
  exact hbound

end ShorePair

/-- The direct residual per unit of unmarked crossing mass. -/
def residualRate : ℝ := beta * (0.003 + 0.00025) / (1 - 0.003/2)

/-- The direct residual uses only the unmarked part of the cut. -/
def directResidual (B : Bundles c x) (S : Finset (Fin n)) : ℝ :=
  ∑ e ∈ edgeFinset n \ B.marked, if e ∈ cutEdges S then residualRate * x e else 0

theorem directResidual_le (B : Bundles c x) {p : Finset (Fin n) → ℝ} {O : Finset (Fin n)}
    (hp : CutPacking c O p) (hx : x ∈ subtourLP n) :
    (∑ S, p S * directResidual B S) ≤ beta * (0.003+0.00025)*B.outside / (1-0.003/2) := by
  simp only [directResidual, mul_sum]
  rw [sum_comm, B.outside_eq, mul_sum, sum_div]
  refine sum_le_sum fun e he => ?_
  have hr : 0 ≤ residualRate * x e := mul_nonneg (by norm_num [residualRate, beta]) (hx.1 e)
  calc
    _ = (∑ S, if e ∈ cutEdges S then p S else 0) * (residualRate * x e) := by
      simp only [sum_mul, ite_mul, zero_mul, mul_ite, mul_zero]
    _ ≤ c e * (residualRate * x e) := mul_le_mul_of_nonneg_right
      (hp.capacity e (mem_sdiff.mp he).1) hr
    _ = _ := by unfold residualRate; ring


/-- A local routing of the small-cut discounts. A reference group is indexed
by (reference tree, unmarked edge). Its bill includes retention scaling, so
the same cut can use different edges on different reference outcomes. -/
structure Assignment {μ : TreeDist n y} {B : Bundles c x}
    (a : Acceptance μ B) (p : Labels n → Finset (Fin n) → ℝ) where
  marginal : Sym2 (Fin n) → ℝ
  reference : TreeDist n marginal
  markedPair : Labels n → ShorePair n
  retainedPair : Sym2 (Fin n) → Labels n → ShorePair n
  normal : Labels n → ℝ
  unmarked : Sym2 (Fin n) → ℝ
  unmarked_nn : ∀ e ∈ edgeFinset n \ B.marked, 0 ≤ unmarked e
  localMarked : ∀ h ∈ B.family, TerminalEstimate (normal h)
  localUnmarked : ∀ e ∈ edgeFinset n \ B.marked, UnmarkedEstimate (unmarked e)
  markedMean : ∀ h ∈ B.family,
    μ.expect (markedPair h).peak ≤ beta*0.115*normal h
  retainedMean : ∀ e ∈ edgeFinset n \ B.marked, ∀ R, reference.prob R ≠ 0 → e ∈ R →
    μ.expect (retainedPair e R).peak ≤ beta*0.115*unmarked e
  other : Labels n → Finset (Fin n) → ℝ
  tests : ReferenceTests μ reference B p other
  route : ∀ T, μ.prob T ≠ 0 → ∀ S, p T S ≠ 0 →
    (if cutSum x S ≤ 2.00025 then cutSum (a.discount T) S else 0) ≤
      other T S +
      (∑ h ∈ B.family, (markedPair h).bill h T S) +
      (∑ e ∈ edgeFinset n \ B.marked,
        reference.expect fun R => if e ∈ R then (retainedPair e R).bill {e} T S else 0) +
      directResidual B S

namespace Assignment
variable {μ : TreeDist n y} {B : Bundles c x} {a : Acceptance μ B}
    {p : Labels n → Finset (Fin n) → ℝ} (d : Assignment a p)

/-- Charges made by the unmarked edge e, averaged over the reference tree. -/
def edgeBill (e : Sym2 (Fin n)) (T : Labels n) : ℝ :=
  d.reference.expect fun R => if e ∈ R then
    ∑ S, p T S * (d.retainedPair e R).bill {e} T S else 0

private theorem edgeBill_eq (e : Sym2 (Fin n)) (T : Labels n) :
    (∑ S, p T S * d.reference.expect (fun R =>
      if e ∈ R then (d.retainedPair e R).bill {e} T S else 0)) = d.edgeBill e T := by
  unfold edgeBill
  simp_rw [← d.reference.expect_mul_left]
  rw [← avg_sum d.reference univ
    (fun S R => p T S * (if e ∈ R then (d.retainedPair e R).bill {e} T S else 0))]
  apply congrArg d.reference.expect
  funext R
  by_cases h : e ∈ R <;> simp [h]

/-- Pointwise estimate for each supported sample. -/
theorem sample_le (hx : x ∈ subtourLP n) {T : Labels n} (hT : μ.prob T ≠ 0)
    (hp : CutPacking c (oddVerts T) (p T)) :
    payment x (a.discount T) (p T) ≤
      (∑ S, p T S * d.other T S) +
      (∑ h ∈ B.family, ((∑ e ∈ h, c e * x e) / 0.9915) * (d.markedPair h).peak T) +
      (∑ e ∈ edgeFinset n \ B.marked, d.edgeBill e T) +
      beta * (0.003+0.00025)*B.outside / (1-0.003/2) := by
  let rhs (S : Finset (Fin n)) := d.other T S +
      (∑ h ∈ B.family, (d.markedPair h).bill h T S) +
      (∑ e ∈ edgeFinset n \ B.marked,
        d.reference.expect fun R => if e ∈ R then (d.retainedPair e R).bill {e} T S else 0) +
      directResidual B S
  have hsum : payment x (a.discount T) (p T) ≤ ∑ S, p T S * rhs S := by
    refine sum_le_sum fun S _ => ?_
    by_cases h : p T S = 0
    · simp [h]
    simpa only [mul_ite, mul_zero] using mul_le_mul_of_nonneg_left (d.route T hT S h) (hp.nonneg S)
  refine hsum.trans ?_
  conv_lhs => simp only [rhs, mul_add, sum_add_distrib]
  refine add_le_add (add_le_add (add_le_add le_rfl ?_) ?_) (directResidual_le B hp hx)
  · simp only [mul_sum]
    rw [sum_comm]
    exact sum_le_sum fun h hh => (d.markedPair h).bundle_bound hp hx hh T
  · simp only [mul_sum]
    rw [sum_comm]
    exact le_of_eq (sum_congr rfl fun e _ => d.edgeBill_eq e T)

/-- The expected contribution of a reference edge has the extra marginal
factor, since it pays only on trees that contain it. -/
theorem edgeBill_mean (hc : IsMetric c)
    (hp : ∀ T, μ.prob T ≠ 0 → CutPacking c (oddVerts T) (p T))
    {e : Sym2 (Fin n)} (he : e ∈ edgeFinset n \ B.marked) :
    μ.expect (d.edgeBill e) ≤ beta*0.115*(d.unmarked e * (c e*x e)) := by
  let K := c e * (beta * 0.115 * d.unmarked e)
  have he' := (mem_sdiff.mp he).1
  have hn : 0 ≤ K := mul_nonneg (hc.nonneg e)
    (mul_nonneg (mul_nonneg beta_pos.le (by norm_num)) (d.unmarked_nn e he))
  unfold edgeBill
  rw [avg_swap μ d.reference (fun T R => if e ∈ R then
    ∑ S, p T S * (d.retainedPair e R).bill {e} T S else 0)]
  refine le_trans (b := d.reference.expect fun R => if e ∈ R then K else 0) ?_ ?_
  · refine avg_mono d.reference fun R hR => ?_
    by_cases her : e ∈ R
    · simp only [ite_eq_left her]
      refine le_trans (b := μ.expect fun T => c e * (d.retainedPair e R).peak T) ?_ ?_
      · exact avg_mono μ fun T hT => (d.retainedPair e R).edge_bound
          (hp T hT) he' (mem_singleton_self _) T
      · rw [μ.expect_mul_left]
        exact mul_le_mul_of_nonneg_left (d.retainedMean e he R hR her) (hc.nonneg e)
    · simp only [ite_eq_right her, μ.expect_const, le_refl]
  · rw [TreeDist.expect]
    simp only [mul_ite, mul_zero, ← sum_filter, ← sum_mul, d.reference.marginals e he']
    exact (mul_le_mul_of_nonneg_right (d.tests.dominated e he') hn).trans_eq (by unfold K; ring)

/-- Sum the expected bills of all marked interfaces. -/
theorem marked_mean (hc : IsMetric c) (hx : x ∈ subtourLP n) :
    μ.expect (fun T => ∑ h ∈ B.family,
      ((∑ e ∈ h, c e * x e) / 0.9915) * (d.markedPair h).peak T) ≤
      beta*0.115*(∑ h ∈ B.family, d.normal h * (∑ e ∈ h, c e * x e) / 0.9915) := by
  rw [avg_sum μ B.family (fun h T => ((∑ e ∈ h, c e*x e) / 0.9915) *
    (d.markedPair h).peak T), mul_sum]
  refine sum_le_sum fun h hh => ?_
  rw [μ.expect_mul_left]
  have hnn : 0 ≤ ∑ e ∈ h, c e*x e := sum_nonneg fun e _ => mul_nonneg (hc.nonneg e) (hx.1 e)
  exact (mul_le_mul_of_nonneg_left (d.markedMean h hh)
    (div_nonneg hnn (by norm_num : (0 : ℝ) ≤ 0.9915))).trans_eq (by ring)

/-- The coverage field used in the expected saving theorem follows by
averaging the separate routes and the independent reference-tree charges. -/
def toChargeData (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (hp : ∀ T, μ.prob T ≠ 0 → CutPacking c (oddVerts T) (p T)) :
    ChargeData a p where
  overhead := μ.expect fun T => ∑ S, p T S * d.other T S
  normal := d.normal
  unmarked := d.unmarked
  tests := d.tests.aggregate hc hp
  localMarked := d.localMarked
  localUnmarked := d.localUnmarked
  cover := by
    have hm := avg_mono μ (fun T hT => d.sample_le hx hT (hp T hT))
    rw [μ.expect_add, μ.expect_add, μ.expect_add, μ.expect_const] at hm
    refine hm.trans (add_le_add (add_le_add (add_le_add le_rfl (d.marked_mean hc hx)) ?_) le_rfl)
    rw [μ.expect_sum _ d.edgeBill, mul_sum]
    exact sum_le_sum fun _ he => d.edgeBill_mean hc hp he

end Assignment
end RecursiveTSP
