import Reservations.RoutePaid
import Reservations.HighLinks
import Reservations.RegionCount

/-! # An LP budget for all the endpoint charges -/
noncomputable section
namespace Reservations.Bands
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual Route Region.Schedule
open RecursiveTSP.Pricing
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R S : Region d}
  {U V W A : Piece n} {e : Label n} {w : Vec n} {G : Edges n}

variable {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  {w₀ w₁ : d.Region → Vec n} {P : d.Region → ℝ} {Y : Finset d.Region} {f : d.Region → Dispatch n}
namespace Schedules

def missedSet (R : d.Region) (U : Piece n) := cutEdges U \ offers U ((L.localPlan R).neighbors U)

def coin (e : Label n) (v : Fin n) (R : d.Region) (U : Piece n) : ℝ :=
  if v ∈ U ∧ e ∈ L.missedSet R U then toll*R.price else 0

def allocation (e : Label n) (v : Fin n) :=
  ∑ R : d.Region, ∑ U ∈ (L.localPlan R).ordinary, L.coin e v R U

def tax (e : Label n) := ∑ v ∈ e.toFinset, L.allocation e v

theorem coin_nn (e v R U) : 0 ≤ L.coin e v R U :=
  ite_nonneg (mul_nonneg toll_pos.le (d.positive R.level).le) le_rfl

theorem allocation_nn (e v) : 0 ≤ L.allocation e v :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => L.coin_nn _ _ _ _

theorem tax_nn (e) : 0 ≤ L.tax e := sum_nonneg fun _ _ => L.allocation_nn _ _

theorem coin_sum (R : d.Region) (U : Piece n) (e : Label n) :
    (∑ v ∈ e.toFinset, L.coin e v R U) =
      if e ∈ L.missedSet R U then toll*R.price else 0 := by
  by_cases he : e ∈ L.missedSet R U
  · obtain ⟨u,hu,v,hv,rfl⟩ := mem_cutEdges_iff''.mp (mem_sdiff.mp he).1
    have hn := mem_compl.mp hv
    rw [Sym2.toFinset_mk_eq,sum_pair (show u ≠ v from fun eq => hn (eq ▸ hu))]
    simp [coin,he,hu,hn]
  simp [coin,he]

theorem tax_eq (e) :
    L.tax e = ∑ R : d.Region, ∑ U ∈ (L.localPlan R).ordinary,
      if e ∈ L.missedSet R U then toll*R.price else 0 := by
  unfold tax allocation
  rw [sum_comm]
  refine sum_congr rfl fun R _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => L.coin_sum _ _ e

theorem tax_total :
    (∑ e ∈ edgeFinset n, L.tax e * x e) = toll*L.QO := by
  simp_rw [L.tax_eq,sum_mul]
  rw [sum_comm,QO,mul_sum]
  refine sum_congr rfl fun R _ => ?_
  rw [sum_comm,← mul_assoc,Region.Schedule.QO,mul_sum]
  refine sum_congr rfl fun U hu => ?_
  have hs : L.missedSet R U ⊆ edgeFinset n :=
    sdiff_subset.trans (cutEdges_subset_edgeFinset'' U)
  simp only [ite_mul,zero_mul,← sum_filter]
  rw [show (edgeFinset n).filter (fun e => e ∈ L.missedSet R U) = L.missedSet R U from by
    ext e; rw [mem_filter,and_iff_right_of_imp (fun h => hs h)],← mul_sum]
  exact congrArg (toll*R.price*·) ((L.localPlan R).all_fee ((L.localPlan R).ordinary_final hu))

theorem covers_coin {v : Fin n} (hu : U ∈ (L.localPlan R).ordinary)
    (hv : v ∈ U) (he : e ∈ L.missedSet R U) : toll*R.price ≤ L.allocation e v := by
  have c := single_le_sum (s := (L.localPlan R).ordinary) (f := L.coin e v R)
    (fun _ _ => L.coin_nn _ _ _ _) hu
  rw [coin,ite_eq_left ⟨hv,he⟩] at c
  exact c.trans (single_le_sum (s := univ) (f := fun S =>
    ∑ W ∈ (L.localPlan S).ordinary, L.coin e v S W)
      (fun _ _ => sum_nonneg fun _ _ => L.coin_nn _ _ _ _) (mem_univ R))

end Schedules

end Reservations.Bands
