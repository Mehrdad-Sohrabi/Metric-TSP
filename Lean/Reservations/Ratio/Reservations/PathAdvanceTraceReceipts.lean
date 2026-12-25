import Reservations.PathAdvanceTraceNet

/-!
# When clipped prices exceed the strongest ordinary bond

A leaf not covered by its peak attachment needs at least four simple
senders, or a double claim on its own pendant tree.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J I : Finset (Piece n)} {U V W X Y Z L P K D : Piece n}
  {H T : Labels q.final.card} {e : Label q.final.card}

namespace BranchBatch
open Paths.Price (eps z₀ X₀)
open MissBatch (solo paired betaFacts cutFacts)
variable (M : q.BranchBatch H T J)

def receipts (W) := ∑ U ∈ M.traceSingles, solo (q.bond q.F U W)
def unmet (W) := ∀ V ∈ J ∩ q.ordinary, min 1 (q.bond q.F V W) < M.traceFees W

theorem double_sub : M.traceDoubles ⊆ M.owners :=
  sdiff_subset.trans (filter_subset _ _)

theorem traced_owner : M.traceSingles ⊆ M.owners :=
  M.trace_sub.trans (filter_subset _ _)

def traceSenders (W) := M.traceSingles.filter fun U => W ∈ q.neighbors U
def externalMass (W) := ∑ U ∈ M.traceSenders W, q.bond q.F U W

theorem as_senders (hw : W ∈ q.isolates J) :
    M.receipts W = ∑ U ∈ M.traceSenders W, solo (q.bond q.F U W) := by
  symm
  refine sum_subset (filter_subset _ _) ?_
  intro U hu hn
  have no : ¬ (q.indexed q.F).Adj U W := fun h => hn (mem_filter.mpr ⟨hu,mem_filter.mpr
    ⟨q.blocks.sub _ (mem_filter.mp M.path.rel.1).1
      (mem_sdiff.mp (mem_filter.mp hw).1).1,q.indexed_le Subset.rfl h⟩⟩)
  rw [solo,bond,ite_eq_right no,mul_zero,min_eq_right betaFacts.1]

theorem receipts_cap (hw : W ∈ q.isolates J) :
    M.receipts W ≤ ((M.traceSenders W).card:ℝ)*eps ∧
    M.receipts W ≤ (Paths.Price.bp:ℝ)*M.externalMass W := by
  rw [M.as_senders hw,externalMass,mul_sum,← nsmul_eq_mul,← sum_const]
  exact ⟨sum_le_sum fun _ _ => min_le_left _ _,sum_le_sum fun _ _ => min_le_right _ _⟩

theorem receipts_peak {z : ℝ} (hw : W ∈ q.isolates J)
    (hz : ∀ V ∈ J ∩ q.ordinary, q.bond q.F V W ≤ z) :
    M.receipts W ≤ ((M.traceSenders W).card:ℝ)*((Paths.Price.bp:ℝ)*z) := by
  rw [M.as_senders hw,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun _ hv => (min_le_right _ _).trans
    (mul_le_mul_of_nonneg_left (hz _ (M.sub (M.traced_owner (mem_filter.mp hv).1))) betaFacts.2.1)

theorem paired_demand (hu : U ∈ M.traceDoubles) (hw : W ∈ q.pendantSet H T J U) :
    M.traceFees W = M.receipts W +
      paired (q.pendantSet H T J U).card (q.bond q.F U W) := by
  change M.receipts W + (∑ V ∈ M.traceDoubles, M.doubleFee V W) = _
  rw [sum_eq_single_of_mem U hu,doubleFee,ite_eq_left hw]
  intro V hv hne
  exact ite_eq_right (fun h => disjoint_left.mp
    (q.pendantSet_disjoint hne) h hw)

theorem unmet_pair (small : (M.traceSenders W).card ≤ 3) (hx : x ∈ subtourLP n) (hw : W ∈ q.isolates J) (h : M.unmet W) :
    ∃ U ∈ M.traceDoubles, W ∈ q.pendantSet H T J U := by
  by_contra! no
  have eq : M.traceFees W = M.receipts W := by
    change M.receipts W + (∑ U ∈ M.traceDoubles, M.doubleFee U W) = _
    rw [sum_eq_zero (f:=fun U => M.doubleFee U W) (fun U hu => ite_eq_right (no U hu)),add_zero]
  obtain ⟨V,hv,hz⟩ := exists_max_image (J ∩ q.ordinary)
    (fun V => q.bond q.F V W) M.path.rel.2.1
  have hn := q.bond_nn hx q.F V W
  have h₁ : ((M.traceSenders W).card:ℝ) ≤ 3 := by
    exact_mod_cast small
  have h₂ := (M.receipts_cap hw).1.trans (mul_le_mul_of_nonneg_right h₁ betaFacts.1)
  have h₃ := (M.receipts_peak hw hz).trans
    (mul_le_mul_of_nonneg_right h₁ (mul_nonneg betaFacts.2.1 hn))
  have h₄ := mul_le_mul_of_nonneg_right betaFacts.2.2.1 hn
  obtain ⟨h₅,h₆,_⟩ := cutFacts
  have hh := h V hv
  rw [eq] at hh
  exact hh.not_ge (le_min (by linarith only [h₂,h₅,h₆,betaFacts.1]) (by linarith only [h₃,h₄]))

end BranchBatch
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.unmet_pair
