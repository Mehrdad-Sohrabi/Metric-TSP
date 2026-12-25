import Reservations.PrimaryLocalLow

/-!
# Construction of the primary records in §13

The two extreme layouts use the panel counts with their mandatory
geometry. Elsewhere the integer ceiling of the preliminary count
already bounds the actual charge. The remaining incidence calculation
must budget these counts together with the split edge charges.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity Classical LocalBits
set_option maxHeartbeats 2400000
set_option maxRecDepth 12500
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J} {Z : D.Family} (reg : D.Regular) (hh : D.Distinct)
    (rest : D.ChildRestriction)

structure Pick (Z : D.Family) (q : D.SinglePair j) (n : ℕ) : Prop where
  count : remainingCount Z q ≤ (n:ℝ)
  high : twice D (row q) → D.height (D.mark q.k) = D.ht q.i →
    UpperPanel.HighTally Z q n
  low : twice D (row q) → D.ht q.i < D.height (D.mark q.k) → ¬ paired q →
    LowerPanel.LowTally Z q n
  tight : (¬twice D (row q) ∨ paired q ∧ D.ht q.i < D.height (D.mark q.k)) →
    n = ⌈remainingCount Z q⌉₊

include reg hh rest
theorem pick_exists (q : D.SinglePair j) (hz : Z j = .single q) : ∃ n, Pick Z q n := by
  by_cases high : twice D (row q) ∧ D.height (D.mark q.k) = D.ht q.i
  · obtain ⟨n,h⟩ := UpperPanel.high_counts reg hh rest hz high.1 high.2
    exact ⟨n,h.count,fun _ _ => h,fun _ lt => (lt.ne high.2.symm).elim,
      fun r => (r.elim (fun no => no high.1) (fun h => h.2.ne high.2.symm)).elim⟩
  by_cases low : twice D (row q) ∧ D.ht q.i < D.height (D.mark q.k) ∧ ¬paired q
  · obtain ⟨n,h⟩ := LowerPanel.low_counts reg hh low.2.2 hz low.1 low.2.1
    exact ⟨n,h.count,fun a b => (high ⟨a,b⟩).elim,fun _ _ _ => h,
      fun r => (r.elim (fun no => no low.1) (fun h => low.2.2 h.1)).elim⟩
  exact ⟨_,Nat.le_ceil _,fun a b => (high ⟨a,b⟩).elim,fun a b c => (low ⟨a,b,c⟩).elim,fun _ => rfl⟩

theorem primary_certified (Z : D.Family) :
    ∃ raw : J → ℕ, PrimaryRecords Z raw ∧
      ∀ j (q : D.SinglePair j), Z j = .single q → Pick Z q (raw j) := by
  have h (j : J) : ∃ n, ∀ q : D.SinglePair j, Z j = .single q → Pick Z q n := by
    by_cases ex : ∃ q, Z j = .single q
    · obtain ⟨q,hz⟩ := ex
      obtain ⟨n,p⟩ := pick_exists reg hh rest q hz
      refine ⟨n,fun q' he => ?_⟩
      obtain rfl := Profile.single.inj (hz.symm.trans he)
      exact p
    exact ⟨0,fun q hq => (ex ⟨q,hq⟩).elim⟩
  choose raw sel using h
  refine ⟨raw,primary_records reg hh raw ?_ ?_ ?_ ?_,sel⟩
  · exact fun j q h _ _ => (sel j q h).count
  · exact fun j q h _ tw e _ => ((sel j q h).high tw e).exceptional
  · exact fun j q h _ tw e _ _ => ((sel j q h).high tw e).short
  exact fun j q h _ tw lt no _ => ((sel j q h).low tw lt no).special

#print axioms primary_certified
end Reservations.Selection.System.Transfer
