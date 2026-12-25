import RecursiveTSP.Pricing
import Reservations.Density

/-!
# Pricing a reservation, Lemma 2.1 (`lem:price`)

The multiset pricing theorem from [GST26a] (`GSTmetric`) can restore all
labels whose forbidden sets the join hits. Here the reserved occurrence, the replacement, and
the upper bound on the replacement cost are independent. The hypothesis
requires connectivity only upon restoring the *missed* tests.
-/
noncomputable section
namespace Reservations
open Finset TSPGap RecursiveTSP.Pricing

variable {ι : Type*} {n : ℕ} {c x : Vec n}

def missed (D : Finset ι) (S : ι → Finset (Label n)) (J : Finset (Label n)) :=
  D.filter fun i => Disjoint J (S i)

theorem missed_subset_triggered {F : Edges n} (hF : ∀ e ∈ F, ¬ e.IsDiag)
    {D : Finset ι} {U : ι → Finset (Fin n)} {S : ι → Finset (Label n)}
    (odd : ∀ i ∈ D, Odd (crossings (U i) F))
    {J : Finset (Label n)} (hj : ∀ e ∈ J, ¬ e.IsDiag) (join : IsJoin (oddSet F) J) :
    missed D S J ⊆ triggered D (fun i => cutEdges (U i) \ S i) J := by
  intro i hi
  obtain ⟨hi,miss⟩ := mem_filter.mp hi
  obtain ⟨e,he,hu⟩ := join_crosses hF hj join (odd i hi)
  exact mem_filter.mpr ⟨hi,e,mem_inter.mpr ⟨he,mem_sdiff.mpr ⟨hu,disjoint_left.mp miss he⟩⟩⟩

/-- Lemma 2.1 (`lem:price`) with the LP cost left unnormalized and the
connectivity condition supplied by `restore`. -/
theorem reservation (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (F : Edges n) (D : Finset ι) (reserved replacement : ι → Label n)
    (U : ι → Finset (Fin n)) (S : ι → Finset (Label n)) (r : ι → ℝ)
    (hF : ∀ e ∈ F, ¬ e.IsDiag)
    (hrep : ∀ i ∈ D, ¬ (replacement i).IsDiag)
    (hr : ∀ i ∈ D, c (replacement i) ≤ r i)
    (odd : ∀ i ∈ D, Odd (crossings (U i) F))
    (restore : ∀ J : Finset (Label n), (∀ e ∈ J, ¬ e.IsDiag) → IsJoin (oddSet F) J →
      (support (F + J.val + copies (missed D S J) replacement)).Connected) :
    TourAt c (cost c (F + copies D reserved) + lpCost c x / 2 -
      ∑ i ∈ D, (c (reserved i) - r i * ∑ e ∈ cutEdges (U i) \ S i, x e)) := by
  let B i := cutEdges (U i) \ S i
  have rest : Restores F D replacement B := by
    intro J hj join
    have sub := missed_subset_triggered (S := S) hF odd hj join
    refine (restore J hj join).mono ?_
    intro u v huv
    refine ⟨Multiset.mem_add.mpr ?_, huv.ne⟩
    rcases Multiset.mem_add.mp huv.1 with he|he
    · exact .inl he
    · obtain ⟨i,hi,hi'⟩ := mem_copies.mp he
      exact .inr (mem_copies.mpr ⟨i,sub hi,hi'⟩)
  obtain ⟨v,w,hw,bound⟩ := pricing hn hc hx F D replacement B hF hrep rest
  refine ⟨v,w,hw,bound.trans ?_⟩
  have extra : (∑ i ∈ D, c (replacement i) * (∑ e ∈ B i, x e)) ≤
      ∑ i ∈ D, r i * (∑ e ∈ B i, x e) :=
    sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hr i hi) (sum_nonneg fun e _ => hx.1 e)
  simp only [cost_add, cost_copies, mul_sub, mul_one, sum_sub_distrib]
  unfold B at *
  linarith

end Reservations
