import Reservations.ZeroNextRDoubleSplit
/-! # §13. A single signed correction to the counted ordinary edge price -/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw.RDouble
open Finset Parity Classical LocalBits DonorTickets DonorGeometry UpperPanel OneHigh OneLow
  RSingle SharedBits PartnerCharge
set_option maxHeartbeats 5200000
set_option maxRecDepth 25000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k i : J} {b : Bool} {M : J → Menu (A:=A)}
    {p : D.SinglePair j} {q : D.SinglePair k} {B : RowPair D (row p)}
    {x : Mask A} {s : J → Bool}
    (reg : D.Regular) (hh : D.Distinct)
    (adj : Adj Z j k) (hp : Z j = .single p) (hq : Z k = .single q)
    (e : Edge p q i b)

variable {cost : J → J → ℝ} (o : Ordinary p q i) (lo : low p)

/- On an ordinary edge the single slot is taken in one of the two orders
of the residual at its low endpoint. -/
include e o in
theorem locate : ∃ (B : RowPair D (row p)) (up : Bool), Aligned B q i b up := by
  rcases lt_or_gt_of_ne (show D.ht q.i ≠ D.ht i from fun h => o.right (D.inj h)) with l|l
  · exact ⟨⟨i,q.i,b,q.b,l,e.left.trans (add_comm _ _)⟩,true,rfl,rfl,rfl,rfl⟩
  exact ⟨⟨q.i,i,q.b,b,l,e.left⟩,false,rfl,rfl,rfl,rfl⟩

include o in
theorem lower_distinct {up : Bool} (a : Aligned B q i b up) : B.t ≠ p.i := by
  unfold Aligned at a
  split at a
  · rw [a.2.2.1]
    exact o.apart.symm
  rw [a.2.2.1]
  exact o.left.symm

/-- The positive term counts just active triples still live. The saving
counts the cells removed from the common grid, including any further
primary or coverage test. -/
def Balance (Z : D.Family) (cost : J → J → ℝ) (M : J → Menu (A:=A))
    (p : D.SinglePair j) (q : D.SinglePair k) (i : J) (b : Bool) : Prop :=
  ∀ (B : RowPair D (row p)) (up : Bool) (r : HighExact.Form),
    Aligned B q i b up → fits B r →
    ticks D (revived Z p q i b) + tariff r up ≤
      ticks D (removed Z B up k i b) + (cost j k + cost k j) +
      min (quote M j k (D.value i b) : ℝ) (quote M k j (D.value i b) : ℝ)

include reg hh adj hp hq e o lo
theorem balance_at {up : Bool} {r : HighExact.Form} (a : Aligned B q i b up) (fit : fits B r) :
    (Due Z cost M j k i b ∧ Due Z cost M k j i b) ↔
      ticks D (revived Z p q i b) + tariff r up ≤
        ticks D (removed Z B up k i b) + (cost j k + cost k j) +
        min (quote M j k (D.value i b) : ℝ) (quote M k j (D.value i b) : ℝ) := by
  have lt := RSingle.below reg hh lo B
  have ht : D.ht B.u < D.ht p.k :=
    (D.unique_top (D.repr_top _ _ B.lt B.eq) (low_exact reg hh lo)).trans_lt (top_le reg hh _)
  have hz := RDouble.split hp hq e a
  rw [exact_count reg hh lt ht (lower_distinct o a) up fit] at hz
  unfold Due
  rw [adjusted_symm Z cost j k,←le_min_iff,adjusted,edgeCount_ticks hh adj e.slot]
  constructor <;> intro z <;> linarith only [hz,z]

theorem both (h : Balance Z cost M p q i b) :
    Due Z cost M j k i b ∧ Due Z cost M k j i b := by
  obtain ⟨B,up,a⟩ := locate e o
  obtain ⟨r,fit⟩ := choose hh (RSingle.below reg hh lo B) (lower_distinct o a)
  exact (balance_at reg hh adj hp hq e o lo a fit).mpr (h B up r a fit)

theorem necessary (h : Due Z cost M j k i b ∧ Due Z cost M k j i b) :
    Balance Z cost M p q i b :=
  fun _ _ _ a fit => (balance_at reg hh adj hp hq e o lo a fit).mp h

end Reservations.Selection.System.Transfer.FixedShares.PortLaw.RDouble
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.RDouble.both
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.RDouble.necessary
