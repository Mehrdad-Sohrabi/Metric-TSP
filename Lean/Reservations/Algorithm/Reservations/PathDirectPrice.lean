import Reservations.PathFunded

/-!
# The direct rank payment from capped LP mass and actual increments
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual
open Paths.Direct
set_option maxHeartbeats 2300000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {U V : Piece n} {J : Finset (Piece n)}

def markedExtra (x : Vec n) (U V : Piece n) :=
  Paths.Global.hiRate*(boosted x U V-surcharge x V)

theorem marked_extra_nn (hx : x ∈ subtourLP n) (hq : q.Full) (hu : U ∈ q.sources V) :
    0 ≤ markedExtra x U V :=
  mul_nonneg Paths.Global.high_nn (sub_nonneg.mpr (q.boost_ge hx hq hu))

theorem direct_price (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (hu : U ∈ q.marked J) (hv : V ∈ usable R.graph J U) :
    Paths.Graphic.charge 0.832 second Paths.Price.cap (q.height J U)+(cutSum x U-2)/2 ≤
      min 1 (pairSum x U V)+markedExtra x U V := by
  rw [charge_eq]
  have hs := q.marked_source hj hu hv
  have hn := q.marked_extra_nn hx hq (mem_sdiff.mp hs).1
  obtain ⟨hU,ho,_,_,ht⟩ := mem_filter.mp hu
  have he := (mem_filter.mp (mem_sdiff.mp ho).1).2.2.2.2.1
  rcases le_total 1 (pairSum x U V) with h|h
  · rw [min_eq_left h]
    exact (hf_cap he (q.height_range hx hq hj U).2).trans (le_add_of_nonneg_right hn)
  obtain ⟨k,hk,hq'⟩ := threshold_test x V
  have h₁ := q.marked_mass hx hq hj hu hv
  have hd : surcharge x V = (k:ℝ)-Column.f := by rw [surcharge,hq']; rfl
  have hf : floor x V = 1-(k:ℝ)-Column.theta := by
    rw [floor,hq']
    change 1-(Column.theta:ℝ)-(k:ℝ) = _
    ring
  rw [hd] at h₁
  have he' := R.child_excess hx (q.final_sub (q.blocks.sub _ (mem_filter.mp hj).1 hU))
  rw [markedExtra,boosted,hd,hf,min_eq_right h]
  exact funded hk ht.le (q.mark_delta hx hq hj hu).le (q.mark_budget _ _)
    (q.height_bound hx hq hj hu).2 he' h₁

end Reservations.Bands.Region.Schedule
