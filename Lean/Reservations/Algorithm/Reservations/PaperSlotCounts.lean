import Reservations.PaperSlotGain

/-!
# Single entries of the §13 comparison from structural data

All gain and loss inequalities in the SingleCounts interface follow
from the table classifications, test-list membership, and orientation.
No numerical acceptance or gain estimate is part of SlotCounts.
-/
noncomputable section
namespace Reservations.Selection.System.SelectiveScan
open Finset Parity TSPGap Classical
set_option maxHeartbeats 1600000
variable {I J A Ω : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype Ω] [Fintype J] (M : D.SelectiveScan Ω)

structure SlotCounts (Z : D.Family) (N : J → Totals) : Prop where
  loss : ∀ j (q : D.SinglePair j), Z j = .single q → ¬D.pairedChild j → LossCount q (N j).τ
  low : ∀ j (q : D.SinglePair j), Z j = .single q →
    D.ht q.i ≤ D.height (D.mark q.k) → D.LowCountP q (extra D N j)
  unrep : ∀ j (q : D.SinglePair j), Z j = .single q →
    D.height (D.mark q.k) < D.ht q.i → ¬D.Represented (D.mark q.k) → extra D N j ≤ 211
  categoryOne : ∀ j (q : D.SinglePair j), Z j = .single q →
    D.height (D.mark q.k) < D.ht q.i → D.Represented (D.mark q.k) →
    ¬D.Represented (D.mark q.i) → extra D N j ≤ 176
  high : ∀ j (q : D.SinglePair j), Z j = .single q →
    D.height (D.mark q.k) < D.ht q.i → D.Represented (D.mark q.k) →
    D.Represented (D.mark q.i) → 0 < extra D N j → M.SlotTests q (extra D N j)

theorem to_positive_counts (hh : D.Distinct) (g : D.Regular) (S : M.Shapes)
    {Z : D.Family} {N : J → Totals}
    (early : ∀ j (q : D.SinglePair j), Z j = .single q →
      D.height (D.mark q.k) < D.ht q.i → M.EarlyTests q)
    (C : M.SlotCounts Z N) : M.PositiveCounts Z N := by
  refine ⟨C.loss,C.low,C.unrep,C.categoryOne,?_⟩
  intro j q hz hl hr lower pos _ _ _ _ b
  exact M.slot_gain hh g S q hl (early j q hz hl) hr lower (C.high j q hz hl hr lower pos) b

theorem slot_counts (hh : D.Distinct) (g : D.Regular) (S : M.Shapes)
    {Z : D.Family} {N : J → Totals}
    (early : ∀ j (q : D.SinglePair j), Z j = .single q →
      D.height (D.mark q.k) < D.ht q.i → M.EarlyTests q)
    (C : M.SlotCounts Z N) : M.SingleCounts Z N :=
  M.positive_counts hh g S early (M.to_positive_counts hh g S early C)

omit [Fintype J] in
theorem slot_tests_unequal (hh : D.Distinct) (g : D.Regular)
    {j : J} (q : D.SinglePair j) (slot : ∃ t f, D.mark q.k + D.mark q.i = D.value t f)
    (diff : D.height (D.mark q.k) ≠ D.height (D.mark q.i))
    {e : ℝ} (cap : e ≤ 105) (orient : 70 < e → ∀ ω, D.Oriented q (M.tests ω)) :
    M.SlotTests q e := by
  have a : D.NoComplement q.k q.i := D.separated_pair hh g slot diff
  have b : D.NoComplement q.i q.k := D.separated_pair hh g (i:=q.i) (k:=q.k) (by rw [add_comm]; exact slot) diff.symm
  refine ⟨slot,fun bad => (bad b).elim,?_⟩
  rcases le_or_gt e 70 with small|big
  · exact Or.inl small
  exact Or.inr ⟨cap,fun bad => (bad a).elim,fun _ => orient big⟩

end Reservations.Selection.System.SelectiveScan
