import Reservations.PathCarrierPayment
import Reservations.PathCarrierBalance

/-!
# Claim (path:token), the two local counts in the global ledger

The two regional counts are combined at χ. Carried excess telescopes
across the hierarchy, with equality not needed across skipped levels.
The charge on marked ancestor edges is the true descendant price.
-/
noncomputable section
namespace Reservations.Grid.PriceFamily.Played.Tracking
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Paths.Global Paths.Graphic Route
set_option maxHeartbeats 3300000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {hx : x ∈ subtourLP n} {L : d.Schedules hx} {T : Labels n} {W : Schedules.Realized L T}
  {chords : ∀ R, Labels (L.localPlan R).final.card}
  {P : PriceFamily L (L.quoted chords)} {a : Played P W} (t : a.Tracking)

def token := t.payment/(Column.B:ℝ)
def weighted (z : d.Region → ℝ) := ∑ R, R.price*z R

theorem token_eq : (Column.B:ℝ)*t.token = t.payment :=
  mul_div_cancel₀ _ b_pos.ne'

theorem blocked_split :
    a.plan.bill.blocked = t.outsideTotal + weighted t.carried := by
  rw [a.blocked_total,outsideTotal,weighted,← sum_add_distrib]
  refine sum_congr rfl fun R _ => ?_
  rw [← mul_add,carried]
  congr 1
  exact_mod_cast (by rw [add_comm,card_inter_add_card_sdiff] :
    (a.blocked R).card = (a.blocked R \ t.carriers R).card + (a.blocked R ∩ t.carriers R).card)

theorem both_counts (hc : IsMetric c) (edit byEnds : d.Region → ℝ)
    (hn : ∀ R, 0 ≤ byEnds R)
    (first : ∀ R, t.carried R + t.outflow R ≤ t.incoming R + untracked (a := a) R +
      remaining (P := P) R + edit R + byEnds R)
    (second : ∀ R, t.carried R ≤ t.incoming R + untracked (a := a) R +
      extra (L := L) R + edit R) :
    weighted t.carried ≤ Nsites L-a.pairs.count + (Column.chi:ℝ)*(P.fixedCount-2*Nsites L) +
      (1-(Column.chi:ℝ))*L.sideContacts.total + weighted (fun R => edit R + byEnds R) := by
  have high : (Column.chi:ℝ) ≤ 1 :=
    by exact_mod_cast (by decide +kernel : Column.chi ≤ 1)
  have m : weighted t.carried + (Column.chi:ℝ)*weighted t.outflow ≤
      weighted t.incoming + weighted (untracked (a := a)) +
      (Column.chi:ℝ)*weighted (remaining (P := P)) +
      (1-(Column.chi:ℝ))*weighted (extra (L := L)) + weighted (fun R => edit R + byEnds R) := by
    unfold weighted
    simp only [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun R _ => ?_
    have h := Paths.Accounting.token chi_pos.le high (hn R) (first R) (second R)
    linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ R.price from (d.positive R.level).le)]
  unfold weighted at m ⊢
  rw [untracked_total,remaining_total,extra_total] at m
  linarith only [m,t.carry hc]

theorem tokens (hc : IsMetric c) (edit byEnds : d.Region → ℝ)
    (hn : ∀ R, 0 ≤ byEnds R)
    (first : ∀ R, t.carried R + t.outflow R ≤ t.incoming R + untracked (a := a) R +
      remaining (P := P) R + edit R + byEnds R)
    (second : ∀ R, t.carried R ≤ t.incoming R + untracked (a := a) R +
      extra (L := L) R + edit R) :
    (Column.B:ℝ)*a.plan.bill.blocked ≤
      (Column.B:ℝ)*t.token + (Column.B:ℝ)*(Nsites L-a.pairs.count) +
      Bprime*(P.fixedCount-2*Nsites L) + ((Column.B:ℝ)-Bprime)*L.sideContacts.total +
      (Column.B:ℝ)*weighted (fun R => edit R + byEnds R) := by
  rw [t.blocked_split,t.token_eq,Bprime]
  linarith only [t.outside_paid,mul_le_mul_of_nonneg_left
    (t.both_counts hc edit byEnds hn first second) b_pos.le]

end Reservations.Grid.PriceFamily.Played.Tracking
