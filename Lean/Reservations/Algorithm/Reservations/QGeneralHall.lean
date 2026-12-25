import Reservations.QDoublePaid
/-! # §13. Transfer the adjusted prices to each weighted path -/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares
open Finset Parity LocalBits Classical PathHall DonorTickets SharedBits PartnerCharge
open Cover.CycleTree (Represents)
set_option maxHeartbeats 650000
set_option maxRecDepth 16000
set_option linter.unusedSectionVars false
variable {I J A V : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {raw : J → ℕ} {j k i : J} {b : Bool}
    {p : D.SinglePair j} {q : D.SinglePair k}

open PortLaw
namespace LocalData
variable (R : LocalData Z raw) (payment : J → J → ℝ) (reg : D.Regular) (hh : D.Distinct)

def Covered : Prop :=
  ∀ {j k i b}, Adj Z j k → D.mark j = D.mark k + D.value i b →
  marked Z j → marked Z k →
    adjusted Z payment j k ≤ ((R.portAt j k).weight (R.portAt k j) : ℝ)


variable (cover : ∀ {j k}, Adj Z j k → adjusted Z payment j k ≤ adjusted Z (ticket D (omitAt Z)) j k)
include reg hh cover in
theorem read_adjusted (paidEdge : R.Covered payment) (h : Adj Z j k) :
    adjusted Z payment j k ≤ ((R.pick j k).side.port.weight (R.pick k j).side.port:ℝ) := by
  obtain ⟨p,hp⟩ := h.is_single
  obtain ⟨q,hq⟩ := h.symm.is_single
  obtain ⟨i,b,e⟩ := linked_repr h.link
  have test (off : ¬(marked Z j ∧ marked Z k)) :
      RemainderTest Z (EmptyRow.rescue Z) p q (R.pick j k).side.port (R.pick k j).side.port i b := by
    simp only [pick,hp,hq]
    by_cases yes : D.Represented (row p)
    · have no := mt (marked_iff hq).mpr (fun t => off ⟨(marked_iff hp).mpr yes,t⟩)
      rw [ite_eq_left yes,ite_eq_right no]
      exact EmptyRow.to_empty reg hh h hq no e p (R.tag reg hh h no).2
    rw [ite_eq_right yes]
    exact EmptyRow.at_empty reg hh h hp yes e q _
  by_cases all : marked Z j ∧ marked Z k
  · have x := paidEdge h e all.1 all.2
    simpa only [pick,hp,hq,ite_eq_left ((marked_iff hp).mp all.1),
      ite_eq_left ((marked_iff hq).mp all.2),portAt] using x
  have other :
      RemainderTest Z (EmptyRow.rescue Z) q p (R.pick k j).side.port (R.pick j k).side.port i b := by
    simp only [pick,hp,hq]
    by_cases yes : D.Represented (row q)
    · have no := mt (marked_iff hp).mpr (fun t => all ⟨t,(marked_iff hq).mpr yes⟩)
      rw [ite_eq_left yes,ite_eq_right no]
      exact EmptyRow.to_empty reg hh h.symm hp no (cancel_right e).symm q (R.tag reg hh h.symm no).2
    rw [ite_eq_right yes]
    exact EmptyRow.at_empty reg hh h.symm hq yes (cancel_right e).symm p _
  have u (a b : J) : ticket D (EmptyRow.rescue Z) a b ≤ ticket D (omitAt Z) a b :=
    ticks_mono fun x s z => .inl (.inl (.inl z))
  apply (cover h).trans
  apply le_trans _ (weight_after reg hh h e (Score.Table.profile (R.entry h) (R.port h))
    (Score.Table.profile (R.entry h.symm) (R.port h.symm)) (test all) other)
  exact sub_le_sub_left (add_le_add (u j k) (u k j)) _

/-- The outstanding joint counts at the two remaining types of edges. -/
def Additional : Prop :=
  ∀ {j k i b}, Adj Z j k → D.mark j = D.mark k + D.value i b →
  ∀ (p : D.SinglePair j) (q : D.SinglePair k), Z j = .single p → Z k = .single q →
    D.Represented (row p) → D.Represented (row q) → p.i ≠ q.i →
      adjusted Z payment j k ≤ ((R.portAt j k).weight (R.portAt k j) : ℝ)


include reg hh cover in
theorem full_cover (a : R.Aligned) (o : R.Additional payment) : R.Covered payment := by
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
  refine (cover h).trans ((adjusted_upper hh h e _).trans ?_)
  exact_mod_cast PartnerCharge.partners reg hh h hp hq e same

def rebated (reg : D.Regular) (hh : D.Distinct) [Fintype I] {f : I → V × V}
    (hg : Represents f D.raw univ)
    (cover : ∀ {j k}, Adj Z j k → adjusted Z payment j k ≤ adjusted Z (ticket D (omitAt Z)) j k)
    (a : R.Aligned) (o : R.Additional payment) :
    AdjustedAssignment Z (Isolated.revise Z raw) payment where
  col := column Z
  row := R.record
  port := R.pick
  entry := R.entry
  port_mem := R.port
  same := column_eq reg hh
  turn := R.separate reg hh hg
  compatible := R.matchable reg hh
  count := R.read_adjusted payment reg hh cover (R.full_cover payment reg hh cover a o)
  vertex := by
    intro j k h w hw
    obtain ⟨p,hp⟩ := h.is_single
    exact (add_le_add_left (cost_le h hp _ hw) _).trans (R.paid h p hp w hw)


end LocalData
end Reservations.Selection.System.Transfer.FixedShares
#print axioms Reservations.Selection.System.Transfer.FixedShares.LocalData.rebated
