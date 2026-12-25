import Reservations.ProposalTodayAssignedData
import Reservations.ProposalTodayAssignedY
import Reservations.ProposalTodayAssignedBill

/-! # The assigned price using the actual common partition

Each assigned coefficient is compared against the two factors on its
whole interval. The multiplier uses the lower endpoint of the refined
row, including when the assigned coefficient has repeated values.
-/
noncomputable section
namespace Reservations.Exterior.Proposals.Small.Survivor.Assigned
open Column
set_option maxHeartbeats 5000000
set_option maxRecDepth 14000

def correction (e : ℝ) : ℝ := if e ≤ 0.20 then 0.10 else 0.12
def score (e u T : ℝ) :=
  min (priceI e u T (correction e)) (priceY e u T)
variable {l e q c η f A B u v m w r ξ T : ℝ}
variable {j : ℚ} {z : Sites.HeadRow}

theorem model_price (D : Model l e q c η f A B)
    (hu : e < u) (hi : u ≤ 1/2) (ht : 0 ≤ T) (hl : T < u-e) :
    1 ≤ q * score e u T * mult l u := by
  have hξ : correction e ≤ 0.12 := by unfold correction;split <;> norm_num
  rw [score,mul_min_of_nonneg _ _ D.positive.le,min_mul_of_nonneg _ _ (D.mult_pos u).le]
  exact le_min (D.sideI hξ hu hi ht hl) (D.sideY hu hi ht hl)

theorem assigned_row (hz : z ∈ Sites.headRows)
    (he : (z.lo:ℝ) ≤ e) (hb : e ≤ (z.hi:ℝ))
    (hu : e < u) (hi : u ≤ 1/2) (ht : 0 ≤ T) (hl : T < u-e) :
    (z.assigned:ℝ) ≤ (K:ℝ)*score e u T*mult z.lo u := by
  have g := of_decide_eq_true (List.all_eq_true.mp geometry_check z hz)
  have hp := (Rat.cast_pos (K:=ℝ)).mpr g.1
  have hh := model_price (data hz he hb) hu hi ht hl
  rw [Rat.cast_div,div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ hp,one_mul] at hh
  exact hh

theorem assigned_price (hj : 0 ≤ j) (he : j < 0.24) (hu : (j:ℝ) < u)
    (hi : u ≤ 1/2) (ht : 0 ≤ T) (hl : T < u-j) :
    ∃ l : ℝ, 0 ≤ l ∧ l ≤ (j:ℝ) ∧
      (Sites.Low.assignedCoeff j:ℝ) ≤ (K:ℝ)*score j u T*mult l u := by
  obtain ⟨z,hz,h0,h1,h2,eq⟩ := Sites.Low.lookupHit Sites.headRows 0 j Sites.Low.complete hj he
  rw [Sites.Low.assignedCoeff,eq]
  have hn := (Rat.cast_le (K:=ℝ)).mpr h1
  exact ⟨z.lo,Rat.cast_nonneg.mpr h0,hn,assigned_row hz hn
    ((Rat.cast_lt (K:=ℝ)).mpr h2).le hu hi ht hl⟩

end Reservations.Exterior.Proposals.Small.Survivor.Assigned
#print axioms Reservations.Exterior.Proposals.Small.Survivor.Assigned.assigned_row
#print axioms Reservations.Exterior.Proposals.Small.Survivor.Assigned.assigned_price
