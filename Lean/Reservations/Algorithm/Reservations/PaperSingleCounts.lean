import Reservations.PaperThirtyFiveAll

/-!
# The loss counts and remaining high gains in §13

The loss hypotheses refer only to order, representation, and the
numbers in the budget table. All four positive counts are covered.
The low gain cases and unrepresented high gain cases require their
table classifications. For represented high gains, the outstanding
estimate concerns a postponed test or a positive gain increment.
-/
noncomputable section
namespace Reservations.Selection.System.SelectiveScan
open Finset Parity TSPGap Classical
set_option maxHeartbeats 1600000
variable {I J A Ω : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype Ω] [Fintype J] (M : D.SelectiveScan Ω)

/-- The configurations for 0, 112, 66, 132 and 35. -/
def LossCount {j : J} (q : D.SinglePair j) (τ : ℝ) : Prop :=
  LossCase q τ ∨ Override q τ ∨ (τ ≤ 35 ∧ Case35 q)

theorem loss_count (hh : D.Distinct) (g : D.Regular) (S : M.Shapes)
    {j : J} (q : D.SinglePair j) {τ : ℝ} (h : LossCount q τ) :
    M.loss j ≤ 1/16 - τ/(4*16384*(Signed.T:ℝ)) := by
  rcases h with h|h|⟨le,h⟩
  · have bound := M.loss_case hh g S q h
    rw [(Profile.single q).calibrated.reserve,ite_eq_right q.single] at bound
    exact bound
  · exact M.override_loss hh g S q h
  have hT : (0:ℝ) ≤ 4*16384*(Signed.T:ℝ) := by norm_num [Signed.T]
  exact (M.count35_all hh g S q h).trans
    (sub_le_sub_left (div_le_div_of_nonneg_right le hT) _)

/-- Table assignments, test ordering, and the remaining high gain estimate. -/
structure SingleCounts (Z : D.Family) (N : J → Totals) : Prop where
  loss : ∀ j (q : D.SinglePair j), Z j = .single q → ¬D.pairedChild j → LossCount q (N j).τ
  low : ∀ j (q : D.SinglePair j), Z j = .single q →
    D.ht q.i ≤ D.height (D.mark q.k) → D.LowCountP q (extra D N j)
  early : ∀ j (q : D.SinglePair j), Z j = .single q →
    D.height (D.mark q.k) < D.ht q.i → M.EarlyTests q
  unrep : ∀ j (q : D.SinglePair j), Z j = .single q →
    D.height (D.mark q.k) < D.ht q.i → ¬D.Represented (D.mark q.k) → extra D N j ≤ 211
  high : ∀ j (q : D.SinglePair j), Z j = .single q →
    D.height (D.mark q.k) < D.ht q.i → D.Represented (D.mark q.k) →
    (0 < extra D N j ∨ ∃ ω, D.hgG (M.tests ω) q.k q.i q.c ≠ 0) →
    ∀ b, 33/256 + extra D N j/(4*16384*(Signed.T:ℝ)) ≤ M.gain j b

theorem of_counts (hh : D.Distinct) (g : D.Regular) (S : M.Shapes)
    {Z : D.Family} {N : J → Totals} (C : M.SingleCounts Z N) : M.SingleRemainder Z N := by
  constructor
  · exact fun j q hz hp _ => M.loss_count hh g S q (C.loss j q hz hp)
  intro j q hz no
  have high : D.height (D.mark q.k) < D.ht q.i := by
    by_contra! low
    exact no (Or.inr ⟨low,C.low j q hz low⟩)
  have unresolved : ¬ M.HighGain q (extra D N j) :=
    fun known => no (Or.inl (Or.inr ⟨high,C.early j q hz high,known⟩))
  have rep : D.Represented (D.mark q.k) := by
    by_contra h
    exact unresolved (Or.inr ⟨C.unrep j q hz high h,h⟩)
  apply C.high j q hz high rep
  by_contra! h
  exact unresolved (Or.inl h)

end Reservations.Selection.System.SelectiveScan
