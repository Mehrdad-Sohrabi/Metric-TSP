import Reservations.DonorNextHighDoubleSpread

/-! # §13. Averaging the positive lower orientation on the covered part -/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw
open Finset Parity Classical DonorTickets DonorGeometry
set_option maxHeartbeats 3000000
set_option maxRecDepth 15000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k l i : J} {b : Bool} {raw : J → ℕ}
    {p : D.SinglePair j} {q : D.SinglePair k}
    (reg : D.Regular) (hh : D.Distinct)


namespace HighSpread
open SharedBits PartnerCharge CompleteIncidence
variable {x : Mask A} {s : J → Bool}
    (h : Adj Z j k) (e : D.mark j = D.mark k + D.value i b)
    (hp : Z j = .single p) (hq : Z k = .single q) (t : q.i = i)

def covered (Z : D.Family) (p : D.SinglePair j) (k i : J) (b : Bool) : SharedBits.Event J A :=
  fun x s => live Z j k i b x s ∧ x (D.mark p.k) = 0 ∧ (Z i).protectedAt x s

def either (Z : D.Family) (p : D.SinglePair j) (k i : J) (b : Bool) : SharedBits.Event J A :=
  fun x s => covered Z p k i b x s ∨ covered Z p k i b x (flip p.i s)

def nonzero (Z : D.Family) (p : D.SinglePair j) (k i : J) (b : Bool) : SharedBits.Event J A :=
  fun x s => either Z p k i b x s ∧ x (D.mark p.i) ≠ 0

include reg hh h hp hq t
theorem pos (hit : covered Z p k i b x s) (act : x (D.mark p.i) = 0) : s p.i = p.b :=
  (lower_positive reg hh h hp hq t ((edge reg hh h p q hit.1.2.1.2.2.1).flip.p_ne hh t)
    hit.1 hit.2.1 act).2.2

theorem half :
    2 * ticks D (covered Z p k i b) ≤ ticks D (either Z p k i b) + ticks D (nonzero Z p k i b) := by
  let f : Draw J A := fun x s => ind (covered Z p k i b x s)
  have bound : D.mean (fun x s => f x s + f x (flip p.i s)) ≤
      D.mean (fun x s => ind (either Z p k i b x s) + ind (nonzero Z p k i b x s)) := by
    apply D.mean_mono
    intro x s
    have force (a : covered Z p k i b x s) (c : covered Z p k i b x (flip p.i s)) :
        x (D.mark p.i) ≠ 0 := by
      intro z
      have v := pos reg hh h hp hq t c z
      simp [flip,pos reg hh h hp hq t a z] at v
    by_cases a : covered Z p k i b x s <;> by_cases c : covered Z p k i b x (flip p.i s)
    · simp [f,ind,either,nonzero,a,c,force a c]
    all_goals simp [f,ind,either,nonzero,a,c] <;> split_ifs <;> norm_num
  rw [D.mean_add,D.mean_add,D.mean_flip] at bound
  unfold ticks
  unfold f at bound
  linarith only [bound]
end HighSpread

end Reservations.Selection.System.Transfer.FixedShares.PortLaw
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.HighSpread.half
