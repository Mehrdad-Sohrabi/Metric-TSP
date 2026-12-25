import Reservations.TransferSeparateProof
import Reservations.PaperLowB
import Reservations.PaperLowC

/-!
# All positive-row source comparisons for the charged plan
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Signed Signed.Table Classical
set_option maxHeartbeats 1750000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J} {Z : D.Family} {w : OwnerPlan Z} {a : Tickets D} {raw : J → ℕ}

namespace Separate

theorem make (reg : D.Regular) (hh : D.Distinct) (hw : NeedsReadable w)
    (ex : TopExclusion D) (pairs : PairFunding w) (q : D.SinglePair j)
    (pe : paired q) (high : markedHigher q) (neq : level D q.k ≠ level D q.i) :
    ∃ g : Frame q, Good g w := by
  obtain ⟨M,b,e⟩ := pe
  rcases high with ⟨le,yes⟩|⟨le,yes⟩
  · have eq : D.mark q.k = D.mark q.i + D.value M b :=
      (cancel_right e.symm).symm.trans (add_comm _ _)
    obtain ⟨p,hp,lo,rel⟩ := identify reg hh Z eq (lt_of_le_of_ne le (Ne.symm neq)) yes
    exact ⟨⟨q.k,q.i,q.c,q.b,.inl ⟨rfl,rfl,rfl,rfl⟩,p,lo,rel⟩,hw,ex,pairs,hp⟩
  have eq : D.mark q.i = D.mark q.k + D.value M b :=
    (cancel_left e.symm).symm.trans (add_comm _ _)
  obtain ⟨p,hp,lo,rel⟩ := identify reg hh Z eq (lt_of_le_of_ne le neq) yes
  exact ⟨⟨q.i,q.k,q.b,q.c,.inr ⟨rfl,rfl,rfl,rfl⟩,p,lo,rel⟩,hw,ex,pairs,hp⟩

theorem both (reg : D.Regular) (hh : D.Distinct) (hw : NeedsReadable w)
    (hfr : FullRegimeNeed w) (ha : AssignedSingletons w) (ht : TicketNeed w a)
    (ex : TopExclusion D) (pairs : PairFunding w)
    (q : D.SinglePair j) (hz : Z j = .single q) (hpc : ¬D.pairedChild j)
    (hn : w.numbers = tableNumbers Z reg hh raw)
    (rep : D.Represented (row q)) (pe : paired q) (high : markedHigher q)
    (off : level D q.k < D.ht q.i ∨ D.ht q.i < level D q.k) :
    paidBoth w q := by
  by_cases tie : level D q.k = level D q.i
  · exact paid_tie reg hh hw hfr ex pairs q tie hpc hz hn rep pe high
  obtain ⟨g,hg⟩ := make reg hh hw ex pairs q pe high tie
  have hα : (w.numbers j).α ≤ 192 := by
    rcases off with lt | lt
    · rw [(targets_eq reg hh q hz hn).1]
      unfold level at lt tie
      simp only [sourceTarget,rep,not_true_eq_false,lt,lt.not_gt,tie,↓reduceIte]
      split_ifs <;> norm_num [targets]
    exact lower_targets reg hh q hz hn rep lt pe
  have hβ := (w.numbers j).beta.2
  intro b C
  have cost (z : Bool) : 1/2 ≤ 32 * D.stageMean j b C (if z then !C else false)
      (panelExcess (Profile.single q) (if z then 55 else 33) (w.src j q.k q.c) (w.src j q.i q.b)) :=
    paid g ⟨reg,hh,hpc,b,C,z⟩ hg hfr ha ht
  have u := cost true
  have l := cost false
  simp only [Bool.false_eq_true,↓reduceIte] at u l
  constructor
  · unfold cSide Totals.takeC
    linarith only [hα,u]
  unfold bSide Totals.takeB
  linarith only [hβ,l]

end Separate

theorem pending (reg : D.Regular) (hh : D.Distinct)
    (hw : NeedsReadable w) (hfr : FullRegimeNeed w) (ha : AssignedSingletons w)
    (ht : TicketNeed w a) (tr : TrianglesNeed w) (ex : TopExclusion D)
    (pairs : PairFunding w) (noPair : NoPairedTriple D)
    (hn : w.numbers = tableNumbers Z reg hh (localCount Z raw))
    (p : PrimaryRecords Z raw) : Pending w where
  paired j q hz hp rep pe high off := Separate.both reg hh hw hfr ha ht ex pairs q hz hp hn rep pe high off
  freeC j q hz hp rep lt off one := low_free_C reg hh w hw hfr noPair q hp hz hn rep lt off one
  freeB j q hz hp rep lt off yes := by
    apply low_free_B reg hh w hw tr hfr noPair q hp hz hn rep lt off yes
    intro tw
    rw [local_single raw q hz,firstCount,ite_eq_left rep]
    exact p.low j q hz hp tw lt off yes

end Reservations.Selection.System.Transfer
#print axioms Reservations.Selection.System.Transfer.pending
