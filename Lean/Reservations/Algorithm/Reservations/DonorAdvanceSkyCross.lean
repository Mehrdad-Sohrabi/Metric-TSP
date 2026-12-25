import Reservations.DonorAdvanceSkyTally

/-! # §13. Two competing reservations at a high residual

When the upper sign is positive a simultaneous upper and lower
request would use both members of one pair. For the opposite sign,
the two requests are contained in the low panel's crossing test.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.UpperPanel.Sky
open Finset Parity Classical LocalBits FixedShares FixedShares.PortLaw
  DonorTickets DonorGeometry SharedBits PartnerCharge
open Cover.CycleTree (Represents)
set_option maxHeartbeats 6500000
set_option maxRecDepth 18500
set_option linter.unusedSectionVars false
variable {I J A V : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j k i : J} {b : Bool} {Z : D.Family}
    {p : D.SinglePair j} {q : D.SinglePair k} {x : Mask A} {s : J → Bool}
    {P : ResidualPair D (row q)} {t : Option Shape} {raw : J → ℕ}
    (reg : D.Regular) (hh : D.Distinct)
open LowerPanel.Joint (askUp askDown)

def request (Z : D.Family) (P : ResidualPair D (row q)) (t : Option Shape)
    (v : A) (x : Mask A) (s : J → Bool) :=
  paid P t x s ∧ x (D.mark k) = 0 ∧ ¬(Z k).protectedAt x s ∧ ¬primary Z k x s ∧
  x (D.mark P.k) = 0 ∧ (askUp P v x s ∨ askDown P v x s ∨ askDown P.swap v x s)

private theorem negative {v : A} (r : request Z P t v x s) (n : s q.k ≠ q.c) :
    LowerPanel.Joint.call Z P v x s := by
  have u := r.1.2.1
  change x (D.value q.i q.b) = x (D.value P.k P.d) + x (D.value P.t P.e) at u
  have eq := cancel_right u
  refine ⟨⟨r.1.1.trans r.1.2.1.symm,eq.symm,?_⟩,r.2⟩
  have h := r.1.2.2
  unfold hits at h
  split at h
  swap
  · contradiction
  next ok =>
    change accepted _ false true (x (D.value P.k P.d)) _ _ _ _ _ (decide (s q.k = q.c)) _ _ _ _ = true at ok
    rw [decide_eq_false n,←eq] at ok
    unfold LowerPanel.hit
    apply ite_eq_left
    change LowerPanel.pass _ _ _ _ _ _ (decide (s q.k = q.c)) _ _ _ _ = true
    rw [decide_eq_false n]
    simp only [LowerPanel.pass,accepted,Bool.and_false,Bool.false_and,Bool.or_false,
      Bool.not_false,Bool.and_true] at ok ⊢
    exact ok

private theorem positive {v w : A} (a : request Z P t v x s)
    (b : request Z P t w x s) (ne : v ≠ w) (pos : s q.k = q.c) : row q = v + w := by
  have pair {v w : A} (u : askUp P v x s) (d : askDown P w x s ∨ askDown P.swap w x s) :
      row q = v + w := by
    rw [u.2]
    rcases d with d|d
    · rw [d.2.2.2.1.mpr pos,d.2.2.2.2]
      exact P.left
    have z : s P.k = !P.d := d.2.2.2.1.mpr pos
    rw [z,d.2.2.2.2]
    exact P.right
  have clash {v w : A} (d : askDown P v x s) (e : askDown P.swap w x s) : False := by
    have u := d.2.2.2.1.mpr pos
    have z : s P.k = !P.d := e.2.2.2.1.mpr pos
    rw [u] at z
    exact (show ∀ b : Bool, b ≠ !b by decide) P.d z
  rcases a.2.2.2.2.2 with u|d <;> rcases b.2.2.2.2.2 with w|e
  · exact (ne (u.2.trans w.2.symm)).elim
  · exact pair u e
  · exact (pair w d).trans (add_comm _ _)
  rcases d with d|d <;> rcases e with e|e
  · exact (ne (d.2.2.2.2.trans e.2.2.2.2.symm)).elim
  · exact (clash d e).elim
  · exact (clash e d).elim
  exact (ne (d.2.2.2.2.trans e.2.2.2.2.symm)).elim

include reg hh
theorem crossing [Fintype I] {f : I → V × V} (hg : Represents f D.raw univ)
    (g : Good q) (adj : Adj Z k j) (other : Adj Z k i) (ne : j ≠ i)
    (a : request Z P t (singletonRow D k j) x s)
    (b : request Z P t (singletonRow D k i) x s) :
    x (D.value q.i q.b) = 0 ∧ ¬∃ r, D.mark r = row q := by
  by_cases h : s q.k = q.c
  · exact (no_multiple reg hh adj other (p:=q) (positive a b (nonsingleton hh ne) h)
      hg (.inl g.2.1)).elim
  exact LowerPanel.Joint.crossing reg hh (negative a h) (negative b h) (nonsingleton hh ne)

end Reservations.Selection.System.Transfer.UpperPanel.Sky
#print axioms Reservations.Selection.System.Transfer.UpperPanel.Sky.crossing
