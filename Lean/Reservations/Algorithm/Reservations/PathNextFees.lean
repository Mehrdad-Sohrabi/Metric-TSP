import Reservations.PathNextOverlap
import Reservations.PathNextCapped

/-!
# §6.7. The capped rates at each pendant isolate

Use the exact prices from the manuscript. A single assigned deficit
costs at most ε beyond its isolate allocation. A paired deficit uses
the positive part of the cost capped at two failures. With several
isolates at that owner its remaining total is at most 2ε.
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

def solo (z : ℝ) := min (eps:ℝ) ((Paths.Price.bp:ℝ)*z)
def duo (z : ℝ) := max 0 ((1+Paths.Global.T)*min (2*(Column.f:ℝ)) z-((Column.R:ℝ)-1))
def paired (k : ℕ) (z : ℝ) := if k = 1 then duo z else min (2*(eps:ℝ)) (duo z)

theorem betaFacts :
    0 ≤ (eps:ℝ) ∧ 0 ≤ (Paths.Price.bp:ℝ) ∧ 3*(Paths.Price.bp:ℝ) ≤ 1 ∧ (Paths.Price.bp:ℝ) ≤ 1+Paths.Global.T ∧
    (Paths.Price.bp:ℝ) = (eps:ℝ)/Column.f ∧ (Paths.Price.bp:ℝ)*Column.f = eps ∧
    (1+Paths.Global.T)*(Column.f:ℝ) = ((Column.R:ℝ)-1)+eps ∧
    0 ≤ (Column.R:ℝ)-1 ∧ 0 ≤ (Column.f:ℝ) := by
  norm_num [Paths.Global.T,Paths.Price.T,Paths.Price.bp,eps,Column.R,Column.B,Column.f,
    Column.v,Column.zeta,Column.mu,Column.rho]

theorem cutFacts :
    4*(eps:ℝ) ≤ z₀ ∧ (z₀:ℝ) < 1 ∧ 2*(eps:ℝ) ≤ Column.f ∧
    Paths.Global.T*(z₀:ℝ)+2*(eps:ℝ) ≤ (Column.R:ℝ)-1 ∧
    Paths.Global.T*(2*(Column.f:ℝ))+(eps:ℝ) ≤ (Column.R:ℝ)-1 ∧
    Paths.Global.T*(2*(Column.f:ℝ))+(Paths.Price.bp:ℝ)*X₀ ≤ (Column.R:ℝ)-1 ∧
    (1+Paths.Global.T)*(2*(Column.f:ℝ))-((Column.R:ℝ)-1)+2*(eps:ℝ) ≤ 1 := by
  norm_num [Paths.Global.T,Paths.Price.T,Paths.Price.bp,eps,z₀,X₀,Paths.Price.Λ,Column.R,Column.B,Column.f,
    Column.v,Column.zeta,Column.mu,Column.rho]

theorem clip_total {ι : Type*} {F : Finset ι} {f : ι → ℝ} {a : ℝ}
    (h : ∀ i ∈ F, 0 ≤ f i) (ha : 0 ≤ a) :
    min a (∑ i ∈ F, f i) ≤ ∑ i ∈ F, min a (f i) := by
  by_cases hall : ∀ i ∈ F, f i ≤ a
  · exact (min_le_right _ _).trans_eq (sum_congr rfl fun i hi => (min_eq_right (hall i hi)).symm)
  push Not at hall
  obtain ⟨i,hi,he⟩ := hall
  refine (min_le_left _ _).trans ?_
  have h₀ := single_le_sum (f:=fun j => min a (f j)) (fun j hj => le_min ha (h j hj)) hi
  rwa [min_eq_left he.le] at h₀

theorem solo_nn {z : ℝ} (h : 0 ≤ z) : 0 ≤ solo z :=
  le_min betaFacts.1 (mul_nonneg betaFacts.2.1 h)

theorem duo_nn (z : ℝ) : 0 ≤ duo z := le_max_left _ _
theorem paired_nn (k : ℕ) (z : ℝ) : 0 ≤ paired k z := by
  unfold paired
  split
  · exact duo_nn _
  exact le_min (mul_nonneg (by norm_num) betaFacts.1) (duo_nn _)

theorem scaled {v m r : ℝ} (hm : 0 ≤ m)
    (hf : v ≤ (Column.f:ℝ)) (hs : v ≤ m+r) :
    (1+Paths.Global.T)*v ≤ ((Column.R:ℝ)-1) + (Paths.Price.bp:ℝ)*m +
      min (eps:ℝ) (((eps:ℝ)/Column.f)*r) := by
  obtain ⟨_,h₁,_,h₂,h₃,h₄,h₅,_⟩ := betaFacts
  rw [← h₃,← sub_le_iff_le_add']
  refine le_min ?_ ?_
  · linarith only [h₅,mul_nonneg h₁ hm,mul_le_mul_of_nonneg_left hf tariff_values.2.1]
  linarith only [h₅,h₄,mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr h₂),
    mul_le_mul_of_nonneg_left hs h₁]

end MissBatch
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.MissBatch.cutFacts
