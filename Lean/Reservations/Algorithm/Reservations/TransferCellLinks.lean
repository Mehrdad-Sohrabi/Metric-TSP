import Reservations.TransferCells

/-!
# From the numerical state table to the owner loads

The residual charge from either direction vanishes if that endpoint
is already covered or primary. It also vanishes when the opposite
endpoint pays, including via the numerical priority rule.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.StateTable
open Finset Parity LocalBits Classical
set_option maxHeartbeats 1550000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {i j k : J} {b : Bool}
    {x : Mask A} {s : J → Bool} (T : StateTable Z) (u : Allocation Z)

def Matches (T : StateTable Z) (u : Allocation Z) : Prop :=
  ∀ {j k i b} x s, level D k = level D j → ¬forced D k →
    u.S.σ j k i b x s ≤ T.share j k i b x s

variable (matches' : T.Matches u)
include matches'

theorem charge_le (tie : level D k = level D j) (off : ¬settled Z j x s) (i : J) (b : Bool) :
    u.edgeCharge j (k,i,b) x s ≤ T.payment j (k,i,b) x s := by
  have nn := T.payment_nn j (k,i,b) x s
  unfold Allocation.edgeCharge
  dsimp only
  split
  swap
  · exact nn
  next h =>
    have no : ¬upfront Z k x s := (h.2.2.resolve_left (fun a => a.1.ne tie)).1
    by_cases paid : settled Z k x s
    · have h1 := ((paid.resolve_left h.2.1).resolve_left no).1
      have use := matches' (i:=i) (b:=b) x s tie (clear_forced h1)
      rw [share,ite_eq_right off,ite_eq_left paid] at use
      exact use.trans nn
    have active : live Z j k i b x s := ⟨tie,h.1,off,paid⟩
    simp only [payment,ind_oneP active,one_mul,fee]
    split
    · exact u.S.le_one _ _ _ _ _ _
    next nf =>
      have use := matches' (i:=i) (b:=b) x s tie nf
      rwa [share,ite_eq_right off,ite_eq_right paid] at use

theorem tied_le (h0 : number (Z j).code = 0) (r : J × J × Bool) (x : Mask A) (s : J → Bool) :
    u.tied j r x s ≤ T.payment j r x s := by
  obtain ⟨k,i,b⟩ := r
  unfold Allocation.tied
  split
  next hit =>
    apply T.charge_le u matches' hit.1
    rintro (a|a|a)
    · exact zero_not_protected h0 a
    · exact hit.2 a
    have := a.1
    omega
  exact T.payment_nn _ _ _ _

theorem residual_le (j : J) (r : J × J × Bool) (x : Mask A) (s : J → Bool) :
    u.residual j r x s ≤ T.payment j r x s := by
  obtain ⟨k,i,b⟩ := r
  unfold Allocation.residual Allocation.tied
  split
  · exact T.payment_nn _ _ _ _
  next off =>
    split
    next hit =>
      apply T.charge_le u matches' hit.1
      rintro (a|a|a)
      · exact off (.inl a)
      · exact hit.2 a
      exact off (.inr a.2)
    exact T.payment_nn _ _ _ _

def exposure (j : J) (C : Bool) :=
  ∑ r : J × J × Bool, ∑ B : Bool,
    mass Z j r.1 r.2.1 r.2.2 / 2 * T.fee j r.1 r.2.1 r.2.2 C B

theorem bill (reg : D.Regular) (hh : D.Distinct)
    (h0 : number (Z j).code = 0) (d C : Bool) :
    u.costs j d C ≤ 32 * T.exposure j C := by
  rw [exposure,mul_sum]
  apply sum_le_sum
  intro r _
  rw [← T.payment_mean reg hh j r d C]
  exact mul_le_mul_of_nonneg_left (D.stage_mono j d C false (T.tied_le u matches' h0 r)) (by norm_num)

theorem bill_one (reg : D.Regular) (hh : D.Distinct) (j : J) (d C : Bool) :
    u.sharedCount j d C ≤ 16384 * T.exposure j C := by
  rw [exposure,mul_sum]
  apply sum_le_sum
  intro r _
  rw [← T.payment_mean reg hh j r d C]
  exact mul_le_mul_of_nonneg_left
    (D.stage_mono j d C false (T.residual_le u matches' j r)) (by norm_num)

structure Solvent (T : StateTable Z) (raw : J → ℕ) : Prop where
  zero : ∀ j M, D.Top (D.ht M) (D.mark j) → ¬D.Represented (D.mark j) → incident D j →
    ∀ C, 8 * tripleRate D j + 32 * T.exposure j C ≤ 8
  one : ∀ j (q : D.SinglePair j), Z j = .single q → ¬D.pairedChild j →
    (incident D j ∨ D.Represented (row q)) →
    let p := firstCount q (raw j)
    ∀ C, (p : ℝ) + 16384 * T.exposure j C ≤ price q p C

theorem edge_tests (reg : D.Regular) (hh : D.Distinct) {raw : J → ℕ} (ok : T.Solvent raw)
    (primary : ∀ j (q : D.SinglePair j), Z j = .single q → ¬D.pairedChild j →
      D.Represented (row q) → primaryCount Z j ≤ raw j) : u.EdgeTests raw where
  zero j M top no inc d C :=
    (add_le_add_right (T.bill u matches' reg hh (no_code no) d C) _).trans
      (ok.zero j M top no inc C)
  positive := primary
  fit j q hz hp inc d C :=
    (add_le_add_right (T.bill_one u matches' reg hh j d C) _).trans (ok.one j q hz hp inc C)
end Reservations.Selection.System.Transfer.StateTable
#print axioms Reservations.Selection.System.Transfer.StateTable.edge_tests
