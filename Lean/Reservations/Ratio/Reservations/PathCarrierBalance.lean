import Reservations.PathCarrierTrace
import Reservations.BirthBalance

/-!
# Claim (path:token), carrying excess from parent to child

The global load at a piece counts every unmarked retained label crossing
that piece. Its excess is paid on the unique level where the piece is a
child and consumed at its formation. Skipped levels only lower that cost.
-/
noncomputable section
namespace Reservations.Grid.PriceFamily.Played.Tracking
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Paths.Global Paths.Graphic Route
set_option maxHeartbeats 2900000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {hx : x ∈ subtourLP n} {L : d.Schedules hx} {T : Labels n} {W : Schedules.Realized L T}
  {chords : ∀ R, Labels (L.localPlan R).final.card}
  {P : PriceFamily L (L.quoted chords)} {a : Played P W} (t : a.Tracking)

def excessAt (U : Piece n) : ℝ := ((t.load U - 1:ℕ):ℝ)
def incoming (R : d.Region) := t.excessAt R.P
def outflow (R : d.Region) := ∑ U ∈ R.children, t.excessAt U

theorem excess_root : t.excessAt univ = 0 := by
  have hz : t.load univ = 0 := Route.quiet fun i _ hi => by
    obtain ⟨_,_,v,hv,rfl⟩ := mem_cutEdges_iff''.mp hi
    exact (mem_compl.mp hv) (mem_univ v)
  simp [excessAt,hz]

theorem carry (hc : IsMetric c) :
    (∑ R, R.price*t.incoming R) ≤ (Column.chi:ℝ)*∑ R, R.price*t.outflow R := by
  have he : (∑ R, R.price*t.outflow R) = ∑ U ∈ members c, arrival hc d.u U * t.excessAt U := by
    rw [← sum_children hc d]
    exact sum_congr rfl fun R _ => mul_sum _ _ _
  rw [he,mul_sum]
  unfold incoming
  rw [← sum_birth hc d _ t.excess_root]
  refine sum_le_sum fun U hu => ?_
  rw [birth_price hc (shift_ok d) hu,← mul_assoc (Column.chi:ℝ)]
  exact mul_le_mul_of_nonneg_right (sub_le_self _ (mul_nonneg
    (sub_nonneg.mpr (show (Column.chi:ℝ) ≤ 1 by
      exact_mod_cast (by decide +kernel : Column.chi ≤ 1)))
    (prices_nn hc (shift_ok d) hu).2.2.1)) (Nat.cast_nonneg _)

def carried (R : d.Region) : ℝ := ((a.blocked R ∩ t.carriers R).card:ℝ)
def untracked (R) := ((L.localPlan R).steps.card:ℝ) - (a.pairs.tracked R).card
def extra (R) := ∑ s ∈ (L.localPlan R).steps,
  ((SiteWitnesses.ordinarySides (L.localPlan R) s).card:ℝ)
def remaining (R) := (L.localPlan R).attachmentCount + (P.search R).stopped.card -
  2*(L.localPlan R).steps.card

theorem untracked_total : (∑ R, R.price*untracked (a := a) R) = Nsites L-a.pairs.count := by
  rw [site_reindex,PairRun.count,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => mul_sub _ _ _

theorem extra_total :
    (∑ R, R.price*extra (L := L) R) = L.sideContacts.total := by
  have h := L.by_region (fun R s => R.price *
    ((SiteWitnesses.ordinarySides (L.localPlan R) s).card:ℝ))
  simp only [← mul_sum] at h
  exact h.symm

theorem remaining_total :
    (∑ R, R.price*remaining (P := P) R) = P.fixedCount-2*Nsites L := by
  rw [fixedCount,attachments,completions,site_reindex,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun _ _ => ?_
  rw [remaining]; ring

end Reservations.Grid.PriceFamily.Played.Tracking
