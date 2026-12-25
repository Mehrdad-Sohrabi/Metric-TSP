import Reservations.PortPartners
import Reservations.DonorNextTag
/-!
# §13. Completion at unrepresented incidences with a joint edge cost
The new omission scheme contains all previously paid events. Thus
either unrepresented endpoint still reduces to the old total bound.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares
open Finset Parity Classical DonorTickets SharedBits DonorGeometry
open Cover.CycleTree (Represents)
set_option maxHeartbeats 5400000
set_option maxRecDepth 18000
set_option linter.unusedSectionVars false
variable {I J A V : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k l i : J} {b : Bool} {raw : J → ℕ}
    {p : D.SinglePair j} {q : D.SinglePair k}

namespace LocalData
variable (R : LocalData Z raw)

def record (j : J) : Score.Record :=
  match Z j with
  | .single p => if D.Represented (row p) then R.recd j else
    EmptyRow.sheet (EmptyRow.col p) (EmptyRow.upper p)
  | _ => R.recd j

def pick (j k : J) : Score.Pick :=
  match Z j with
  | .single p => if D.Represented (row p) then R.pos j k else
    EmptyRow.label (EmptyRow.col p) (EmptyRow.sign D j k)
  | _ => R.pos j k

theorem entry (h : Adj Z j k) : R.record j ∈ Score.actual.rows (column Z j) := by
  obtain ⟨p,hp⟩ := h.is_single
  simp only [record,hp]
  split
  · exact R.listed h ((marked_iff hp).mpr (by assumption))
  exact EmptyRow.listed_at hp

theorem port (h : Adj Z j k) : R.pick j k ∈ (R.record j).ports := by
  obtain ⟨p,hp⟩ := h.is_single
  simp only [record,pick,hp]
  split
  · exact R.used h ((marked_iff hp).mpr (by assumption))
  exact EmptyRow.assigned ..

variable (reg : D.Regular) (hh : D.Distinct)
include reg hh
theorem tag (h : Adj Z j k) (un : ¬D.Represented (row q)) :
    marked Z j ∧ EmptyRow.oppositeP (R.pos j k).side.port := by
  obtain ⟨p,hp⟩ := h.is_single
  obtain ⟨i,b,e⟩ := linked_repr h.symm.link
  have yes := (EmptyRow.opposite reg hh h.symm un e p).2.1
  have m := (marked_iff hp).mpr yes
  obtain ⟨s,off⟩ := EmptyRow.opposite_slot reg hh h un p
  obtain ⟨a,r⟩ := R.actualP h p hp yes s
  rw [decide_eq_false off] at r
  exact ⟨m,EmptyRow.validP (R.listed h m) (R.used h m) a r⟩

theorem matchable (h : Adj Z j k) :
    (R.pick j k).side.port.compatible (R.pick k j).side.port = true := by
  obtain ⟨p,hp⟩ := h.is_single
  obtain ⟨q,hq⟩ := h.symm.is_single
  simp only [pick,hp,hq]
  by_cases yes : D.Represented (row p)
  · rw [ite_eq_left yes]
    split
    · exact R.compatible h ((marked_iff hp).mpr yes) ((marked_iff hq).mpr (by assumption))
    next no => exact (EmptyRow.compatible (R.tag reg hh h no).2 _ _).2
  have z := R.tag reg hh h.symm yes
  rw [ite_eq_right yes,ite_eq_left ((marked_iff hq).mp z.1)]
  exact (EmptyRow.compatible z.2 _ _).1

omit reg hh in
theorem paid (h : Adj Z j k) (p : D.SinglePair j) (hp : Z j = .single p)
    (w : ℕ) (hw : Score.validWeight w) :
    residualPrice p (firstCount p (Isolated.revise Z raw j)) w +
      w * (Port.credit (column Z j) (R.pick j k).side.port (R.pick k j).side.port:ℝ) ≤
        ((R.record j).cost.atWeight w:ℝ) := by
  obtain ⟨q,hq⟩ := h.symm.is_single
  simp only [pick,record,hp,hq]
  by_cases yes : D.Represented (row p)
  · have a := R.price h p hp yes w hw
    simp only [yes,↓reduceIte]
    rw [marked_iff hq] at a
    split
    next rep => rwa [ite_eq_left rep] at a
    next no =>
      rw [EmptyRow.zero_bonus]
      rw [ite_eq_right no] at a
      simpa only [Nat.cast_zero] using a
  simp only [yes,↓reduceIte]
  exact EmptyRow.priced _ _ _ _ _ yes w hw

variable [Fintype I] {f : I → V × V} (hg : Represents f D.raw univ)
include hg
theorem separate (h : Adj Z j k) (g : Adj Z j l) (ne : k ≠ l) :
    (R.pick j k).group ≠ (R.pick j l).group := by
  obtain ⟨p,hp⟩ := h.is_single
  simp only [pick,hp]
  split
  next rep =>
    exact DonorGeometry.distinct (id:=fun a b => (R.pos a b).group) (p:=p) reg hh h g hg
      (fun h' g' => R.group h' g' p hp rep) ne
  next un => exact EmptyRow.separate reg hh hg h g ne un


end LocalData

namespace LocalData
open PartnerCharge
variable (R : LocalData Z raw)
    (reg : D.Regular) (hh : D.Distinct)

def portAt (j k : J) := (R.pos j k).side.port

theorem listedAt (h : Adj Z j k) (m : marked Z j) :
    R.portAt j k ∈ checkedColumns.ports (column Z j) := by
  rw [← Score.actual.same]
  exact List.mem_map.mpr ⟨_, Score.mem (R.listed h m) (R.used h m),rfl⟩

def Charges : Prop :=
  ∀ {j k i b}, Adj Z j k → D.mark j = D.mark k + D.value i b →
  marked Z j → marked Z k →
    ticks D (remainder Z (omitAt Z) j k i b) ≤ ((R.portAt j k).weight (R.portAt k j) : ℝ)

include reg hh
theorem read_price (paidEdge : R.Charges) (h : Adj Z j k) :
    adjusted Z (ticket D (omitAt Z)) j k ≤ ((R.pick j k).side.port.weight (R.pick k j).side.port:ℝ) := by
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
  · apply (adjusted_upper hh h e _).trans
    have x := paidEdge h e all.1 all.2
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
  apply le_trans _ (weight_after reg hh h e (Score.Table.profile (R.entry h) (R.port h))
    (Score.Table.profile (R.entry h.symm) (R.port h.symm)) (test all) other)
  exact sub_le_sub_left (add_le_add (u j k) (u k j)) _

end LocalData
end Reservations.Selection.System.Transfer.FixedShares
#print axioms Reservations.Selection.System.Transfer.FixedShares.LocalData.read_price
