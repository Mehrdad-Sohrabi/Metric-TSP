import Reservations.SpokePayments

/-!
# Full-list financing and premium upgrades

Pay the complete integrated slack at coefficient 7.30. Fees for
the three remaining comparisons are kept separate.
-/
noncomputable section
namespace Reservations.Grid
open TSPGap Finset Classical RecursiveTSP Column Bands Bands.Schedules
set_option maxHeartbeats 1800000
variable {n : ℕ} {c x : Vec n} {D : Bands c x} {hx : x ∈ subtourLP n}
variable {L : D.Schedules hx} {T K₀ : Finset (Label n)} (Q : Realized L T)

def improved (hc : IsMetric c) (a : Additional) : PairBudget.Gains :=
  { steps Q hc a with full := L.joint hc + Q.bonus }

def localFunds (i : Fin L.m) := L.price i*retained Q i + 7.30*(Q.balance i + Q.unspent i)

def jointFunds (a : Additional) :=
  (∑ i, localFunds Q i) + 13.51*a.split + 1.04*a.later + 2.70*a.spokes

theorem improved_coverage (hc : IsMetric c) (a : Additional) :
    Coverage Q hc (improved Q hc a) (jointFunds Q a) := by
  have e := steps_cover Q hc a
  dsimp only [Coverage,PairBudget.Gains.sum,improved,steps,allowanceTotal,jointFunds,
    localFunds,Realized.bonus,atSites] at e ⊢
  rw [sum_add_distrib,← mul_sum]
  linear_combination e

theorem improved_advances (hn : 3 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1)
    (ht : IsKruskal (-c) K₀) (hT : Greedy L.priorityKey T)
    {a : Additional}
    (m : let g := metricData hn hc hx unit ht
         Modified Q hc (g.H D.u) (g.D D.u) a) :
    let g := metricData hn hc hx unit ht
    Advances Q (g.H D.u) (g.D D.u) (improved Q hc a) := by
  intro g
  obtain ⟨s,_,b,d,e⟩ := funded Q (by_score Q hn hc unit ht) m
  refine ⟨s,fun _ => ?_,b,d,e⟩
  apply (Q.joint_tour hn hc unit ht hT).mono
  dsimp only [baseline,improved,g]
  exact le_of_eq (by ring)

variable {i : Fin L.m} {A V : Piece n}

theorem funds_nonneg (hc : IsMetric c) (hT : Greedy L.priorityKey T) (i : Fin L.m) :
    0 ≤ localFunds Q i :=
  add_nonneg (mul_nonneg (D.positive _).le (retained_nn Q i)) (mul_nonneg (by norm_num)
    (add_nonneg (Q.balance_nonneg hc hT i) (Q.unspent_nonneg i)))

theorem cheap_pair_funds (hc : IsMetric c) (hT : Greedy L.priorityKey T)
    (small : (L.trial i).z < (fH:ℝ)) (low : Q.pairPrice i < 0.020) :
    L.price i * (0.073+2*0.35*0.03) ≤ localFunds Q i :=
  (mul_le_mul_of_nonneg_left (Q.low_mate small low) (D.positive _).le).trans
    (le_add_of_nonneg_right (mul_nonneg (by norm_num)
      (add_nonneg (Q.balance_nonneg hc hT i) (Q.unspent_nonneg i))))

theorem assignment_funds (hc : IsMetric c) (hT : Greedy L.priorityKey T)
    (hp : L.Principal i) (ha : A ∈ (L.step i).ends) (hv : V ∈ (L.step i).rest)
    (mass : 0.65 ≤ (L.site i).link A V) (high : 0.020 ≤ Q.pairPrice i) :
    L.price i * (if 0.020 ≤ L.contactPremium i A V
      then 0.073+2*0.35*0.03 else 3*L.contactPremium i A V) ≤ localFunds Q i := by
  have h := Q.assignment_margin hc hT hp ha hv mass high
  have p : 0 ≤ L.price i := (D.positive _).le
  have h₁ : 0 ≤ L.price i*retained Q i := mul_nonneg p (retained_nn Q i)
  have h₂ := Q.unspent_nonneg i
  unfold adjustedUnit at h
  norm_num [Column.u] at h
  unfold localFunds
  split
  · rename_i e
    norm_num at e
    rw [min_eq_left e] at h
    linarith only [h,h₁,h₂,p]
  rename_i e
  norm_num at e
  have h₃ := mul_nonneg p (show 0 ≤ L.contactPremium i A V from surcharge_nn _ _)
  rw [min_eq_right e.le] at h
  linarith only [h,h₁,h₂,h₃]

end Reservations.Grid
