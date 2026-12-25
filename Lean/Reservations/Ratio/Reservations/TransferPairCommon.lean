import Reservations.TransferPairTable
import Reservations.TransferMutualPanel

/-!
# All paired source bounds with no represented donor at a common top

When a donor has higher mark top than its partner, only the case
of a represented higher mark remains to be verified separately.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity Classical
set_option maxHeartbeats 1300000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j : J} {w : OwnerPlan Z} {a : Tickets D}
    (reg : D.Regular) (hh : D.Distinct) (hw : NeedsReadable w)
    (hfr : FullRegimeNeed w) (ha : AssignedSingletons w)
    (ht : TicketNeed w a) (hp : ZeroPairs w)
    (q : D.SinglePair j) (hpc : ¬D.pairedChild j)
    {P₀ : J → ℕ} (hz : Z j = .single q) (hn : w.numbers = tableNumbers Z reg hh P₀)

/-- At a strict comparison it is the higher donor that still matters. -/
def markedHigher (q : D.SinglePair j) : Prop :=
  (level D q.i ≤ level D q.k ∧ D.Represented (D.mark q.k)) ∨
    (level D q.k ≤ level D q.i ∧ D.Represented (D.mark q.i))

include reg hh hw hfr ha ht hp hpc hz hn
theorem pair_common (rep : D.Represented (row q)) (lt : level D q.k < D.ht q.i)
    (pe : paired q) (eq : level D q.k = level D q.i)
    (nk : ¬D.Represented (D.mark q.k)) (ni : ¬D.Represented (D.mark q.i)) :
    paidBoth w q := by
  have bound (b C z : Bool) : 3/256 ≤ D.stageMean j b C (if z then !C else false)
      (panelExcess (Profile.single q) (if z then 55 else 33) (w.src j q.k q.c) (w.src j q.i q.b)) := by
    by_cases un : unmarked D q.k
    · exact ticket_panel reg hh hw ha ht q hpc pe eq un b C z
    unfold unmarked at un
    push Not at un
    obtain ⟨N,own⟩ := un
    obtain ⟨M,d,e⟩ := pe
    have em : D.mark q.k = D.mark q.i + D.value M d :=
      (cancel_right e.symm).symm.trans (add_comm _ _)
    have top : D.Top (D.ht N) (D.mark q.k) := by
      rw [own]
      exact D.height_top reg (hh.nz _)
    have low : D.ht M < D.ht N := (shared_below reg hh em eq.symm).trans_eq own.symm
    exact mutual_panel reg hh hw hfr hp q hpc e top (own.trans_lt lt) low
      (no_code nk) (no_code ni) b C z
  obtain ⟨leC,leB⟩ := pair_targets reg hh q hz hn rep lt ni
  intro b C
  constructor
  · exact le_trans (show (w.numbers j).takeC ≤ 3/256 by
      unfold Totals.takeC;linarith only [leC]) (bound b C true)
  exact le_trans (show (w.numbers j).takeB ≤ 3/256 by
    unfold Totals.takeB;linarith only [leB]) (bound b C false)

theorem pair_base (rep : D.Represented (row q)) (lt : level D q.k < D.ht q.i)
    (pe : paired q) (no : ¬markedHigher q) :
    paidBoth w q := by
  have sep : separatedZero q ∨ level D q.k = level D q.i := by
    rcases lt_trichotomy (level D q.k) (level D q.i) with h|h|h
    · exact .inl (.inr ⟨h,fun r => no (.inr ⟨h.le,r⟩)⟩)
    · exact .inr h
    exact .inl (.inl ⟨h,fun r => no (.inl ⟨h.le,r⟩)⟩)
  rcases sep with sep|eq
  · exact half_pair reg hh hw hfr q hpc pe sep (half_targets reg hh q hz hn rep lt sep)
  exact pair_common reg hh hw hfr ha ht hp q hpc hz hn rep lt pe eq
    (fun r => no (.inl ⟨eq.symm.le,r⟩)) (fun r => no (.inr ⟨eq.le,r⟩))
end Reservations.Selection.System.Transfer
#print axioms Reservations.Selection.System.Transfer.pair_base
