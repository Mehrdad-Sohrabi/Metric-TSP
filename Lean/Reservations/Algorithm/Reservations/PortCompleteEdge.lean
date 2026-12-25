import Reservations.PortCompleteTable
import Reservations.DonorNextData
/-! # §13. All Q incidences from categories 1, 2 and 3
These use the direct 1024 inequality from the actual event. All
record choices on the other side work, in both directions.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.LocalData
open Finset Parity Classical SharedBits DonorTickets PartnerCharge
open Cover.CycleTree (Represents)
set_option maxHeartbeats 4400000
set_option maxRecDepth 16000
set_option linter.unusedSectionVars false
variable {I J A V : Type} [AddCommGroup A] [Module F A] {D : System I J A}
  [Fintype J] {j k i : J} {b : Bool} {Z : D.Family} {raw : J → ℕ}
  {p : D.SinglePair j} {q : D.SinglePair k}
  (R : LocalData Z raw) (reg : D.Regular) (hh : D.Distinct) (a : R.Aligned)
  (h : Adj Z j k) (e : D.mark j = D.mark k + D.value i b)
  (hp : Z j = .single p) (hq : Z k = .single q)
  (rp : D.Represented (row p)) (rq : D.Represented (row q))
  (t : q.i = i)

include reg hh a h e hp hq rp rq t
theorem complete_tariff (off : ¬PortLaw.high p) :
    1024 ≤ (R.portAt j k).weight (R.portAt k j) ∧
    1024 ≤ (R.portAt k j).weight (R.portAt j k) := by
  have E := PortLaw.edge reg hh h p q e
  have m := a h e p q hp hq rp rq
  have n := a h.symm E.flip.slot q p hq hp rq rp
  have u := R.listedAt h ((marked_iff hp).mpr rp)
  have v := R.listedAt h.symm ((marked_iff hq).mpr rq)
  rw [←column_eq reg hh h] at v
  have f := n.atP t (E.flip.p_exclusive hh t)
  have y := (E.flip.owner hh t)
  have z := mt (PortLaw.cat_five rp).mp off
  rw [←m.cat] at z
  have rep : D.Represented (D.mark q.i) := y ▸ rp
  rw [decide_eq_true rep] at f
  exact (tablePQ v u f.1 f.2 (m.atQ t).1 z m.positive).symm

theorem complete_above (hi : D.height (D.mark p.k) < D.ht p.i) :
    ticks D (remainder Z (omitAt Z) j k i b) ≤ ((R.portAt j k).weight (R.portAt k j) : ℝ) ∧
    ticks D (remainder Z (omitAt Z) k j i b) ≤ ((R.portAt k j).weight (R.portAt j k) : ℝ) := by
  have E := PortLaw.edge reg hh h p q e
  have c := R.complete_tariff reg hh a h e hp hq rp rq t hi.ne
  have u := CompleteIncidence.high_1024 reg hh h hp hq t (E.flip.p_ne hh t) hi rp e
  constructor
  · apply le_trans _ (u.trans (by exact_mod_cast c.1))
    exact ticks_mono fun x s r => ⟨r.1,fun d => r.2.1 (.inl (.inl d)),fun d => r.2.2 (.inl (.inl d))⟩
  apply le_trans _ (u.trans (by exact_mod_cast c.2))
  exact ticks_mono fun x s r => ⟨r.1.swap,fun d => r.2.2 (.inl (.inl d)),fun d => r.2.1 (.inl (.inl d))⟩

end Reservations.Selection.System.Transfer.FixedShares.LocalData
#print axioms Reservations.Selection.System.Transfer.FixedShares.LocalData.complete_above
