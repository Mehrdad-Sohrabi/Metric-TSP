import Reservations.PathNextCollect

/-!
# §6.7. Foreign charges and the unique paired charge at an isolate
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 3400000
set_option maxRecDepth 7600
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J I : Finset (Piece n)} {U V W X Y Z C : Piece n}
  {H T : Labels q.final.card} {e : Label q.final.card}

namespace MissBatch
open Paths.Price (eps z₀ X₀)
variable (M : q.MissBatch H T J)

def senders (W) := M.singles.filter fun U => W ∈ q.neighbors U
def externalMass (W) := ∑ U ∈ M.senders W, q.bond q.F U W

theorem as_senders (hw : W ∈ q.isolates J) :
    M.receipts W = ∑ U ∈ M.senders W, solo (q.bond q.F U W) := by
  symm
  refine sum_subset (filter_subset _ _) ?_
  intro U hu hn
  have no : ¬ (q.indexed q.F).Adj U W := fun h => hn (mem_filter.mpr ⟨hu,mem_filter.mpr
    ⟨q.blocks.sub _ (mem_filter.mp M.path.g.rel.1).1
      (mem_sdiff.mp (mem_filter.mp hw).1).1,q.indexed_le Subset.rfl h⟩⟩)
  rw [solo,bond,ite_eq_right no,mul_zero,min_eq_right betaFacts.1]

theorem senders_crowd : M.senders W ⊆ M.crowd W := by
  intro U hu
  obtain ⟨hu,h⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨M.single_sub hu,h⟩

theorem senders_foreign (hu : U ∈ M.doubles) (hw : W ∈ q.stake H T J U) :
    M.senders W ⊆ M.foreign W := by
  intro V hv
  have hv' := M.senders_crowd hv
  have ne : U ≠ V := fun e => (mem_sdiff.mp hu).2 (e.symm ▸ (mem_filter.mp hv).1)
  exact mem_filter.mpr ⟨hv',disjoint_left.mp (M.path.stake_disjoint (M.sub (M.double_sub hu))
    (M.sub (mem_filter.mp hv').1) ne) hw⟩

theorem receipts_cap (hw : W ∈ q.isolates J) :
    M.receipts W ≤ ((M.senders W).card:ℝ)*eps ∧
    M.receipts W ≤ (Paths.Price.bp:ℝ)*M.externalMass W := by
  rw [M.as_senders hw,externalMass,mul_sum,← nsmul_eq_mul,← sum_const]
  exact ⟨sum_le_sum fun _ _ => min_le_left _ _,sum_le_sum fun _ _ => min_le_right _ _⟩

theorem receipts_peak {z : ℝ} (hw : W ∈ q.isolates J)
    (hz : ∀ V ∈ J ∩ q.ordinary, q.bond q.F V W ≤ z) :
    M.receipts W ≤ ((M.senders W).card:ℝ)*((Paths.Price.bp:ℝ)*z) := by
  rw [M.as_senders hw,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun _ hv => (min_le_right _ _).trans
    (mul_le_mul_of_nonneg_left (hz _ (M.sub (M.single_sub (mem_filter.mp hv).1))) betaFacts.2.1)

theorem paired_demand (hu : U ∈ M.doubles) (hw : W ∈ q.stake H T J U) :
    M.demand W = M.receipts W +
      paired (q.stake H T J U).card (q.bond q.F U W) := by
  rw [demand,sum_eq_single_of_mem U hu,doubleFee,ite_eq_left hw]
  intro V hv hne
  exact ite_eq_right (fun h => disjoint_left.mp
    (M.path.stake_disjoint (M.sub (M.double_sub hv)) (M.sub (M.double_sub hu)) hne) h hw)

theorem unmet_pair (hx : x ∈ subtourLP n) (hw : W ∈ q.isolates J) (h : M.unmet W) :
    ∃ U ∈ M.doubles, W ∈ q.stake H T J U := by
  by_contra! no
  have eq : M.demand W = M.receipts W := by
    rw [demand,sum_eq_zero (f:=fun U => M.doubleFee U W) (fun U hu => ite_eq_right (no U hu)),add_zero]
  obtain ⟨V,hv,hz⟩ := exists_max_image (J ∩ q.ordinary)
    (fun V => q.bond q.F V W) M.path.g.rel.2.1
  have hn := q.bond_nn hx q.F V W
  have h₁ : ((M.senders W).card:ℝ) ≤ 3 := by
    exact_mod_cast (card_le_card M.senders_crowd).trans (M.crowd_le hw)
  have h₂ := (M.receipts_cap hw).1.trans (mul_le_mul_of_nonneg_right h₁ betaFacts.1)
  have h₃ := (M.receipts_peak hw hz).trans
    (mul_le_mul_of_nonneg_right h₁ (mul_nonneg betaFacts.2.1 hn))
  have h₄ := mul_le_mul_of_nonneg_right betaFacts.2.2.1 hn
  obtain ⟨h₅,h₆,_⟩ := cutFacts
  have hh := h V hv
  rw [eq] at hh
  exact hh.not_ge (le_min (by linarith only [h₂,h₅,h₆,betaFacts.1]) (by linarith only [h₃,h₄]))

end MissBatch
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.MissBatch.unmet_pair
