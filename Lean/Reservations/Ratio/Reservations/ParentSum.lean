import Reservations.PairIncidence
import Reservations.RegionMap

/-! # Parent charges in the regional incidence bound -/
noncomputable section
namespace Reservations.Grid
open TSPGap Finset Classical RecursiveTSP.Price Column
set_option maxHeartbeats 1700000
variable {n : ℕ} {c x : Vec n} {D : Bands c x}

theorem regional_le (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (r : Fin n) (D : Bands c x) :
    (∑ P : D.Region, P.price * cellCharge x r P.P) ≤ regionCost hc x r D.u := by
  let S := univ.filter (fun P : D.Region => P.P ≠ univ)
  let f := fun U => birth hc D.u U * cellCharge x r U
  have hi : (S.image Bands.Region.P) ⊆ members c := by
    intro U hu
    obtain ⟨P,hp,rfl⟩ := mem_image.mp hu
    exact (region_birth hc P (mem_filter.mp hp).2).1
  calc
    _ = ∑ P ∈ S, P.price * cellCharge x r P.P := by
      symm
      refine sum_subset (subset_univ S) fun P _ h => ?_
      have he : P.P = univ := by simpa [S] using h
      have h0 : cutSum x univ = 0 := by
        have hem : cutEdges (univ : Finset (Fin n)) = ∅ := by
          ext e; induction e using Sym2.inductionOn with
          | _ u v => simp [mem_cutEdges_pair]
        simp [cutSum,hem]
      simp [he,cellCharge,h0]
    _ = ∑ U ∈ S.image Bands.Region.P, f U := by
      rw [sum_image Bands.Region.P_injective.injOn]
      refine sum_congr rfl fun P h => ?_
      unfold f
      rw [(region_birth hc P (mem_filter.mp h).2).2]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hi fun U h _ =>
      mul_nonneg (prices_nn hc (shift_ok D) h).2.1
        (cellCharge_nonneg hx r (member_info h).1)
end Reservations.Grid
