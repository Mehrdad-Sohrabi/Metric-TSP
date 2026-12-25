import Reservations.PathNetComponents

/-!
# Integer profiles certified by the direct-edge comparison

Every integer parameter is computed on the given block and its heavy basis.
The test retains the two-terminal exception in the direct-component count.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)}
  {S : q.PriceSeed} {B : q.BlockTrees}

def ProfileTest (t m p k z : ℕ) : Prop :=
  417*z + 256*p + 365*(2+m-t) ≤ 379*(t-p-2*k) + 7*(k-1)

instance (t m p k z : ℕ) : Decidable (ProfileTest t m p k z) := by
  unfold ProfileTest
  infer_instance

theorem profile_ineq {t m p k z : ℕ} (hk : 1 ≤ k) (hp : p+2*k ≤ t)
    (h : ProfileTest t m p k z) :
    0.417*(z:ℝ) + 0.256*p + 0.365*max 0 (2+(m:ℝ)-t)
      - 0.379*((t:ℝ)-p-2*k) - 0.007*((k:ℝ)-1) ≤ 0 := by
  have hh : 417*(z:ℝ) + 256*p + 365*↑(2+m-t:ℕ) ≤
      379*↑(t-p-2*k:ℕ) + 7*↑(k-1:ℕ) := by
    unfold ProfileTest at h
    exact_mod_cast h
  rw [Nat.cast_sub (show 2*k ≤ t-p by omega),Nat.cast_sub (show p ≤ t by omega),Nat.cast_sub hk] at hh
  have eq : (↑(2+m-t:ℕ):ℝ) = max 0 (2+(m:ℝ)-t) := by
    rcases le_total t (2+m) with h|h
    · rw [Nat.cast_sub h,max_eq_right]
      · push_cast;ring
      · exact sub_nonneg.mpr (by exact_mod_cast h)
    · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,max_eq_left]
      exact sub_nonpos.mpr (by exact_mod_cast h)
  rw [eq] at hh
  push_cast at hh
  linarith only [hh]

def netProfile (B : q.BlockTrees) (J) :=
  ProfileTest (q.terminals J).card (q.marked J).card (q.isolates J).card
    (q.heavyClasses (B.heavy J) J).card (q.cycles J)

instance (B : q.BlockTrees) (J) : Decidable (netProfile B J) := by
  unfold netProfile
  infer_instance

namespace PriceRun
variable (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n)

/-- A block passing the integer test needs none of the remaining allowances. -/
theorem net_paid (hx : x ∈ subtourLP n) (hq : q.Full) (hj : q.relevant J)
    (h : netProfile B J) : P.blockNet A G J ≤ 0 := by
  have hh := B.basis _ (mem_filter.mp hj.1).1
  have hk := q.classes_positive hj.2.1 (B.heavy J)
  have hp := q.classes_bound hj.1 hh (q.relevant_two hj)
  have he := profile_ineq (t:=(q.terminals J).card) (m:=(q.marked J).card)
    (p:=(q.isolates J).card) (z:=q.cycles J) hk (by omega) h
  have hv := P.net_component A G hx hq hj
  have hg : 0 ≤ P.groupsAt A J := by
    rw [groupsAt,dite_eq_left hj.1]
    exact Nat.cast_nonneg _
  have hd : 0 ≤ directCount B J := le_max_left _ _
  unfold endPenalty spare at hv
  push_cast at hv
  linarith only [he,hv,hg,hd,mul_nonneg qe_nonneg (q.hard_nn hx J),q.direct_nonneg hx hq hj.1,
    B.refund_nn (mem_filter.mp hj.1).1]

theorem forest_paid (hx : x ∈ subtourLP n) (hq : q.Full) (hj : q.relevant J)
    (h₀ : q.cycles J = 0)
    (h : (q.marked J).card + 2 + (q.isolates J).card ≤
      (q.terminals J).card + ((q.terminals J).card - (q.isolates J).card -
        2*(q.heavyClasses (B.heavy J) J).card))
    (h' : 2*(q.isolates J).card + 2*(q.heavyClasses (B.heavy J) J).card ≤
      (q.terminals J).card) :
    P.blockNet A G J ≤ 0 := by
  apply P.net_paid A G hx hq hj
  unfold netProfile ProfileTest
  omega

theorem forest_clear (hx : x ∈ subtourLP n) (hq : q.Full) (hj : q.relevant J)
    (h₀ : q.cycles J = 0) (hp : (q.isolates J).card = 0)
    (hs : 2 + 2*(q.heavyClasses (B.heavy J) J).card ≤ (q.terminals J).card ∨
          (q.marked J).card + 2 ≤ (q.terminals J).card) :
    P.blockNet A G J ≤ 0 := by
  have hm := card_le_card (q.mark_terminal_base J)
  apply P.net_paid A G hx hq hj
  unfold netProfile ProfileTest
  omega

/-- One nontrivial heavy component without isolates. This includes a single
cycle on at least six terminals and all trees on at least four terminals. -/
theorem connected_paid (hx : x ∈ subtourLP n) (hq : q.Full) (hj : q.relevant J)
    (hp : (q.isolates J).card = 0) (hk : (q.heavyClasses (B.heavy J) J).card = 1)
    (hs : (q.cycles J = 0 ∧ 4 ≤ (q.terminals J).card) ∨
      (6 ≤ (q.terminals J).card ∧ 2*q.cycles J + 3 ≤ (q.terminals J).card)) :
    P.blockNet A G J ≤ 0 := by
  have hm := card_le_card (q.mark_terminal_base J)
  apply P.net_paid A G hx hq hj
  unfold netProfile ProfileTest
  omega

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.connected_paid
