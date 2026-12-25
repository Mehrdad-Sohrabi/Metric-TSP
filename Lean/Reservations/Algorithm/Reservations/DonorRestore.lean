import Reservations.DonorExceptions

/-!
# §13, physical histograms with funded exceptions

Exclude events already charged to one of the two endpoints. The
path bounds apply to what is left, and the same Hall proof holds
for the actual, unmodified edges with the enlarged capacities.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares
open Finset Parity LocalBits Classical PathHall DonorTickets SharedBits
set_option maxHeartbeats 3500000
set_option maxRecDepth 13000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {raw : J → ℕ} {i j k l : J} {b : Bool}
    {p : D.SinglePair j} {q : D.SinglePair k}

/-- The only probabilistic input for a single oriented incidence.
The total bound suffices when either record has no histogram. -/
def RemainderTest (Z : D.Family) (F₀ : Omitted J A) (p : D.SinglePair j) (q : D.SinglePair k)
    (P Q : Port) (i : J) (b : Bool) : Prop :=
  ∃ E : SharedBits.Event J A, (∀ x s, remainder Z F₀ j k i b x s → E x s) ∧
    if P.profile.counts.isEmpty || Q.profile.counts.isEmpty then
      ticks D E ≤ P.total
    else SplitTest p q P E

theorem weight_after {F₀ : Omitted J A} (reg : D.Regular) (hh : D.Distinct) (h : Adj Z j k)
    (e : D.mark j = D.mark k + D.value i b) {P Q : Port}
    (hp : P.profile.valid = true) (hq : Q.profile.valid = true)
    (left : RemainderTest Z F₀ p q P Q i b) (right : RemainderTest Z F₀ q p Q P i b) :
    adjusted Z (ticket D F₀) j k ≤ (P.weight Q:ℝ) := by
  obtain ⟨same,other⟩ := upper_opposite reg hh h p q
  obtain ⟨L,le,lh⟩ := left
  obtain ⟨R,re,rh⟩ := right
  apply le_trans (adjusted_upper hh h e F₀)
  apply coupled_weight hp hq
  apply coupled_of_split p q same other le (fun x s hit => re x s hit.flip)
  rw [Bool.or_comm] at rh
  split <;> rename_i branch <;> simp only [branch,↓reduceIte] at lh rh <;> exact ⟨lh,rh⟩

/-- Incidence-level witnesses for the represented component.
The shared column, the relative orientation, the split of the actual
mass and every multi-owner inequality are consequences. -/
structure RepairedRecords (Z : D.Family) (raw : J → ℕ) (E : Omitted J A) where
  accounts : Envelopes Z raw E
  recd : J → Score.Record
  pos : J → J → Score.Pick
  listed : ∀ {j k}, Adj Z j k → recd j ∈ Score.actual.rows (column Z j)
  used : ∀ {j k}, Adj Z j k → pos j k ∈ (recd j).ports
  separate : ∀ {j k l}, Adj Z j k → Adj Z j l → k ≠ l → (pos j k).group ≠ (pos j l).group
  matchable : ∀ {j k}, Adj Z j k →
    (pos j k).side.port.compatible (pos k j).side.port = true
  bins : ∀ {j k i b}, Adj Z j k → D.mark j = D.mark k + D.value i b →
    ∀ (p : D.SinglePair j) (q : D.SinglePair k), Z j = .single p → Z k = .single q →
      RemainderTest Z E p q (pos j k).side.port (pos k j).side.port i b
  price : ∀ {j k}, Adj Z j k → ∀ p : D.SinglePair j, Z j = .single p →
    ∀ w : ℕ, Score.validWeight w →
      residualPrice p (firstCount p (raw j)) w +
      w * (Port.credit (column Z j) (pos j k).side.port (pos k j).side.port:ℝ) ≤
        ((recd j).cost.atWeight w:ℝ)

namespace RepairedRecords
variable {E : Omitted J A} (R : RepairedRecords Z raw E) (reg : D.Regular) (hh : D.Distinct)

theorem mass_bound (h : Adj Z j k) (reg : D.Regular) (hh : D.Distinct) :
    adjusted Z (ticket D E) j k ≤ ((R.pos j k).side.port.weight (R.pos k j).side.port:ℝ) := by
  obtain ⟨p,hp⟩ := h.is_single
  obtain ⟨q,hq⟩ := h.symm.is_single
  obtain ⟨i,b,e⟩ := linked_repr h.link
  apply weight_after reg hh h e (Score.Table.profile (R.listed h) (R.used h))
    (Score.Table.profile (R.listed h.symm) (R.used h.symm)) (R.bins h e p q hp hq)
  exact R.bins h.symm (cancel_right e).symm q p hq hp

def read (R : RepairedRecords Z raw E) (reg : D.Regular) (hh : D.Distinct) :
    AdjustedAssignment Z raw (ticket D E) where
  col := column Z
  row := R.recd
  port := R.pos
  entry := R.listed
  port_mem := R.used
  same := column_eq reg hh
  turn := R.separate
  compatible := R.matchable
  count := fun h => R.mass_bound h reg hh
  vertex := by
    intro j k h w hw
    obtain ⟨p,hp⟩ := h.is_single
    exact (add_le_add_left (cost_le h hp raw hw) _).trans (R.price h p hp w hw)

include R reg hh in
theorem words : Words Z (enlarged Z raw) :=
  words_with_rebates R.accounts.splits (R.read reg hh)

end RepairedRecords
end Reservations.Selection.System.Transfer.FixedShares
#print axioms Reservations.Selection.System.Transfer.FixedShares.RepairedRecords.words
