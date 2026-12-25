import Reservations.PrimaryLocalSaving
/-!
# From the preliminary counts to all primary load bounds (§13)
The third reduction is automatic in the paired height case. A row
without an owner has no strict charge and needs at most 1024 per
representation, regardless of the lower layout.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity Classical
set_option maxHeartbeats 2100000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j : J}

def thirdSaving (q : D.SinglePair j) : ℝ :=
  if D.height (D.mark q.k) < D.ht q.i ∧ ∃ y, D.mark y = row q then 128 else 0

def remainingCount (Z : D.Family) (q : D.SinglePair j) :=
  if ∃ y, D.mark y = row q then preCount Z q - thirdSaving q
  else min (preCount Z q) (if twice D (row q) then 2048 else 1024)

theorem remaining_upper (reg : D.Regular) (hh : D.Distinct)
    (q : D.SinglePair j) (hz : Z j = .single q) (hp : ¬ D.pairedChild j)
    (rep : D.Represented (row q)) : primaryCount Z j ≤ remainingCount Z q := by
  have pre : primaryCount Z j ≤ preCount Z q := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply D.charge_mono
    intro x s
    by_cases h : primary Z j x s
    · simp [ind,h,preliminary_contains reg hh q hz hp rep h]
    rw [ind,ite_eq_right h]
    exact ind_nonneg _
  unfold remainingCount
  split
  next own =>
    unfold thirdSaving
    split
    next h =>
      obtain ⟨y,mark⟩ := own
      obtain ⟨M,d,e⟩ := high_paired q reg hh h.1 rep
      exact le_sub_iff_add_le.mpr (Third.save128 reg hh q hz hp h.1 e mark)
    rwa [sub_zero]
  next no =>
    have off : ∀ k, row q ≠ D.mark k := fun k eq => no ⟨k,eq.symm⟩
    refine le_min pre ?_
    split
    next h =>
      obtain ⟨P⟩ := h.pair
      exact two_unowned reg hh q hz hp off P
    next h =>
      obtain ⟨u,t,a,b,lt,eq⟩ := rep
      exact one_unowned reg hh q hz hp off h ⟨u,t,a,b,lt,eq⟩

theorem primary_records (reg : D.Regular) (hh : D.Distinct) (raw : J → ℕ)
    (counts : ∀ j (q : D.SinglePair j), Z j = .single q → ¬ D.pairedChild j →
      D.Represented (row q) → remainingCount Z q ≤ raw j)
    (unrepresented : ∀ j (q : D.SinglePair j), Z j = .single q → ¬ D.pairedChild j →
      twice D (row q) → D.height (D.mark q.k) = D.ht q.i →
      ¬ D.Represented (D.mark q.k) → HighRecord Z q (raw j))
    (represented : ∀ j (q : D.SinglePair j), Z j = .single q → ¬ D.pairedChild j →
      twice D (row q) → D.height (D.mark q.k) = D.ht q.i →
      D.Represented (D.mark q.k) → ¬ D.Represented (D.mark q.i) →
      shortUpper q → ShortRecord q (raw j))
    (low : ∀ j (q : D.SinglePair j), Z j = .single q → ¬ D.pairedChild j →
      twice D (row q) → D.ht q.i < D.height (D.mark q.k) → ¬ paired q →
      D.Represented (D.mark q.i) → LowRecord q (raw j)) : PrimaryRecords Z raw :=
  ⟨fun j q hz hp rep => (remaining_upper reg hh q hz hp rep).trans (counts j q hz hp rep),
    unrepresented,represented,low⟩

#print axioms primary_records
end Reservations.Selection.System.Transfer
