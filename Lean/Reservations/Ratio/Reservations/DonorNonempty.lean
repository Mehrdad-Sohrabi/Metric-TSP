import Reservations.DonorRelief

/-!
# §13, the remaining tests involve only represented residual rows

Given labels and prices for the residuals with one or two
representations, supply the unrepresented rows, their turns, and
all edge counts with at least one unrepresented residual. Edges
with two represented residuals still need their marginal counts.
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

def marked (Z : D.Family) (j : J) : Prop :=
  ∃ p : D.SinglePair j, Z j = .single p ∧ D.Represented (row p)

theorem marked_iff (hp : Z j = .single p) : marked Z j ↔ D.Represented (row p) := by
  refine ⟨?_,fun h => ⟨p,hp,h⟩⟩
  rintro ⟨r,e,h⟩
  obtain rfl := Profile.single.inj (hp.symm.trans e)
  exact h

structure PositiveRecords (Z : D.Family) (raw : J → ℕ) where
  recd : J → Score.Record
  pos : J → J → Score.Pick
  listed : ∀ {j k}, Adj Z j k → marked Z j → recd j ∈ Score.actual.rows (column Z j)
  used : ∀ {j k}, Adj Z j k → marked Z j → pos j k ∈ (recd j).ports
  group : ∀ {j k l}, Adj Z j k → Adj Z j l → ∀ p : D.SinglePair j,
    Z j = .single p → D.Represented (row p) → (pos j k).group = (pos j l).group →
    singletonRow D j k = singletonRow D j l ∨
      (row p = singletonRow D j k + singletonRow D j l ∧ multiple p)
  actualP : ∀ {j k}, Adj Z j k → ∀ p : D.SinglePair j,
    Z j = .single p → D.Represented (row p) →
    singletonRow D j k = D.value p.i (!p.b) →
      (pos j k).side.port.role = .P ∧
        (pos j k).side.port.represented = decide (D.Represented (D.mark p.i))
  compatible : ∀ {j k}, Adj Z j k → marked Z j → marked Z k →
    (pos j k).side.port.compatible (pos k j).side.port = true
  bins : ∀ {j k i b}, Adj Z j k → D.mark j = D.mark k + D.value i b →
    ∀ (p : D.SinglePair j) (q : D.SinglePair k), Z j = .single p → Z k = .single q →
      D.Represented (row p) → D.Represented (row q) →
      RemainderTest Z (EmptyRow.relief Z) p q (pos j k).side.port (pos k j).side.port i b
  price : ∀ {j k}, Adj Z j k → ∀ p : D.SinglePair j, Z j = .single p →
    D.Represented (row p) → ∀ w : ℕ, Score.validWeight w →
      residualPrice p (firstCount p (Isolated.revise Z raw j)) w +
      w * ((if marked Z k then Port.credit (column Z j) (pos j k).side.port
        (pos k j).side.port else 0):ℝ) ≤ ((recd j).cost.atWeight w:ℝ)

namespace PositiveRecords
variable (R : PositiveRecords Z raw)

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

theorem test (h : Adj Z j k) (e : D.mark j = D.mark k + D.value i b)
    (p : D.SinglePair j) (q : D.SinglePair k) (hp : Z j = .single p) (hq : Z k = .single q) :
    RemainderTest Z (EmptyRow.relief Z) p q (R.pick j k).side.port (R.pick k j).side.port i b := by
  simp only [pick,hp,hq]
  by_cases yes : D.Represented (row p)
  · rw [ite_eq_left yes]
    split
    next rep => exact R.bins h e p q hp hq yes rep
    next no =>
      exact EmptyRow.included (a:=EmptyRow.rescue Z) (fun _ _ _ _ u => .inl u)
        (EmptyRow.to_empty reg hh h hq no e p (R.tag reg hh h no).2)
  rw [ite_eq_right yes]
  exact EmptyRow.included (a:=EmptyRow.rescue Z) (fun _ _ _ _ u => .inl u)
    (EmptyRow.at_empty reg hh h hp yes e q _)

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

def complete (R : PositiveRecords Z raw) (reg : D.Regular) (hh : D.Distinct)
    {f : I → V × V} (hg : Represents f D.raw univ) (pre : PrimaryRecords Z raw) :
    RepairedRecords Z (Isolated.revise Z raw) (EmptyRow.relief Z) where
  accounts := EmptyRow.relief_accounts reg hh pre
  recd := R.record
  pos := R.pick
  listed := R.entry
  used := R.port
  separate := R.separate reg hh hg
  matchable := R.matchable reg hh
  bins := R.test reg hh
  price := R.paid

include R in
theorem words (pre : PrimaryRecords Z raw) :
    Words Z (enlarged Z (Isolated.revise Z raw)) :=
  (R.complete reg hh hg pre).words reg hh

end PositiveRecords
end Reservations.Selection.System.Transfer.FixedShares
#print axioms Reservations.Selection.System.Transfer.FixedShares.PositiveRecords.words
