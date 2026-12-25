import Reservations.PortCompletion
/-! # §13. Restore the debited events in the physical Hall flow -/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares
open Finset Parity LocalBits Classical PathHall DonorTickets SharedBits PartnerCharge
open Cover.CycleTree (Represents)
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
set_option linter.unusedSectionVars false
variable {I J A V : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {raw : J → ℕ} {j k i : J} {b : Bool}
    {p : D.SinglePair j} {q : D.SinglePair k}

namespace LocalData
variable (R : LocalData Z raw) (reg : D.Regular) (hh : D.Distinct)

def Aligned : Prop :=
  ∀ {j k i b}, Adj Z j k → D.mark j = D.mark k + D.value i b →
  ∀ (p : D.SinglePair j) (q : D.SinglePair k), Z j = .single p → Z k = .single q →
  D.Represented (row p) → D.Represented (row q) → PortLaw.Matches p i q.i (R.portAt j k)

/-- The outstanding joint counts at the two remaining types of edges. -/
def OtherCharges : Prop :=
  ∀ {j k i b}, Adj Z j k → D.mark j = D.mark k + D.value i b →
  ∀ (p : D.SinglePair j) (q : D.SinglePair k), Z j = .single p → Z k = .single q →
    D.Represented (row p) → D.Represented (row q) → p.i ≠ q.i →
      ticks D (remainder Z (omitAt Z) j k i b) ≤ ((R.portAt j k).weight (R.portAt k j) : ℝ)

include reg hh
theorem all_weights (a : R.Aligned) (o : R.OtherCharges) : R.Charges := by
  intro j k i b h e u v
  obtain ⟨p,hp⟩ := h.is_single
  obtain ⟨q,hq⟩ := h.symm.is_single
  have rp := (marked_iff hp).mp u
  have rq := (marked_iff hq).mp v
  by_cases same : p.i = q.i
  swap
  · exact o h e p q hp hq rp rq same
  have E := PortLaw.edge reg hh h p q e
  have n : q.i ≠ i := fun t => E.p_exclusive hh (same.trans t) t
  have m := R.listedAt h.symm v
  rw [← column_eq reg hh h] at m
  rw [listedD (R.listedAt h u) m ((a h e p q hp hq rp rq).d same n).1
    ((a h.symm (cancel_right e).symm q p hq hp rq rp).d same.symm (fun t => n (same.symm.trans t))).1]
  exact_mod_cast PartnerCharge.partners reg hh h hp hq e same

def assign (reg : D.Regular) (hh : D.Distinct) [Fintype I] {f : I → V × V}
    (hg : Represents f D.raw univ) (a : R.Aligned) (o : R.OtherCharges) :
    AdjustedAssignment Z (Isolated.revise Z raw) (ticket D (omitAt Z)) where
  col := column Z
  row := R.record
  port := R.pick
  entry := R.entry
  port_mem := R.port
  same := column_eq reg hh
  turn := R.separate reg hh hg
  compatible := R.matchable reg hh
  count := R.read_price reg hh (R.all_weights reg hh a o)
  vertex := by
    intro j k h w hw
    obtain ⟨p,hp⟩ := h.is_single
    exact (add_le_add_left (cost_le h hp _ hw) _).trans (R.paid h p hp w hw)

theorem transfer [Fintype I] {f : I → V × V} (hg : Represents f D.raw univ)
    (pre : PrimaryRecords Z raw)
    (sel : ∀ j (p : D.SinglePair j), Z j = .single p → Pick Z p (raw j))
    (S : LocalData Z (changeAt Z raw)) (a : S.Aligned) (o : S.OtherCharges) :
    Words Z (enlarged Z (Isolated.revise Z raw)) := by
  have w := words_with_rebates (PartnerCharge.accounts reg hh pre).splits
    (S.assign reg hh hg a o)
  have ve {j k} (a : Adj Z j k) (w : J → ℕ) :
      vertex (enlarged Z (Isolated.revise Z (changeAt Z raw))) w j =
      vertex (enlarged Z (Isolated.revise Z raw)) w j := by
    obtain ⟨p,hp,off⟩ := single_of_code (Z:=Z) a.facts.1.1
    have eq := room_eq reg hh hp off (sel j p hp) a.actual_path
    simp only [vertex,PathHall.room,eq]
  refine ⟨enlarged_nn _ _,?_,?_,?_⟩
  · intro u hu a b ab ha hb
    simpa only [ve ab,ve ab.symm] using w.two u hu ab ha hb
  · intro u hu a b c ab bc ac ha hb hc
    simpa only [ve ab,ve bc,ve bc.symm] using w.three u hu ab bc ac ha hb hc
  · intro u hu a b c d ab bc cd ac bd ha hb hc hd
    simpa only [ve ab,ve bc,ve cd,ve cd.symm] using w.four u hu ab bc cd ac bd ha hb hc hd

end LocalData
end Reservations.Selection.System.Transfer.FixedShares
#print axioms Reservations.Selection.System.Transfer.FixedShares.LocalData.transfer
