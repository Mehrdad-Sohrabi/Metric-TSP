import Reservations.PaperRecordReserve

/-!
# Both source estimates for an unrepresented upper donor at equal top

The input names the actual profile and table. The only high-record
hypotheses are the four geometric lines of HighRecord.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity Classical
set_option maxHeartbeats 2200000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J}

theorem paid_upper_plain (reg : D.Regular) (hh : D.Distinct)
    (Z : D.Family) (w : OwnerPlan Z) (hw : NeedsReadable w)
    (ht : TrianglesNeed w) (hfr : FullRegimeNeed w) (ha : AssignedSingletons w)
    (q : D.SinglePair j) (hpc : ¬D.pairedChild j) {raw : J → ℕ}
    (hz : Z j = .single q) (hn : w.numbers = tableNumbers Z reg hh raw)
    (eq : D.height (D.mark q.k) = D.ht q.i)
    (no : ¬D.Represented (D.mark q.k)) (rep : D.Represented (row q))
    (record : twice D (row q) → HighRecord Z q (raw j)) :
    paidBoth w q := by
  intro b C
  refine ⟨fully_funded_C reg hh hw hfr q hpc eq no b C,?_⟩
  have top := D.height_top reg (hh.nz q.k)
  rw [eq] at top
  have goal := (targets_eq reg hh q hz hn).2
  by_cases tw : twice D (row q)
  · obtain ⟨wide,fresh,other⟩ := record tw
    by_cases represented : D.Represented (D.mark q.i)
    · simp only [sourceTarget,rep,not_true_eq_false,eq,lt_self_iff_false,no,not_false_eq_true,
        tw,represented,↓reduceIte] at goal
      by_cases count : raw j = 2016
      · obtain ⟨P,a,tag,rel⟩ := wide count
        apply tagged_marked_B reg hh Z w hw ht q hpc top no P rel _ b C
        exact .inr ⟨by rw [goal];norm_num [count,targets],.inl tag⟩
      by_cases small : raw j = 1952
      · have hb : (w.numbers j).β ≤ 56 := by rw [goal];norm_num [small,targets]
        obtain ⟨P,rel⟩ := other small represented
        rcases rel with e|e|⟨e,layout⟩
        · exact tagged_marked_B reg hh Z w hw ht q hpc top no P e
            (.inr ⟨hb,.inr (.inl rfl)⟩) b C
        · exact tagged_marked_B reg hh Z w hw ht q hpc top no P e
            (.inr ⟨hb,.inr (.inr rfl)⟩) b C
        exact double_paired_B reg hh Z w q hpc top P e layout hb b C
      by_cases med : raw j = 1984
      · have hb : (w.numbers j).β ≤ 48 := by rw [goal];norm_num [med,targets]
        obtain ⟨P,rel⟩ := fresh med represented
        rcases rel with fr|e|e
        · exact fresh_marked_B reg hh Z w hw ht q hpc top no P fr (by linarith) b C
        · exact tagged_marked_B reg hh Z w hw ht q hpc top no P e (.inl hb) b C
        exact tagged_marked_B reg hh Z w hw ht q hpc top no P e (.inl hb) b C
      apply double_mark_B reg hh Z w hw ht q hpc top no tw _ b C
      rw [goal]
      norm_num [count,small,med,targets]
    simp only [sourceTarget,rep,not_true_eq_false,eq,lt_self_iff_false,no,not_false_eq_true,
      tw,represented,↓reduceIte] at goal
    by_cases count : raw j = 2016
    · obtain ⟨P,a,tag,rel⟩ := wide count
      apply high_plain_B reg hh Z w hw ht hfr ha q hpc top no represented P rel tag _ b C
      rw [goal]
      norm_num [count,targets]
    apply double_plain_B reg hh Z w hw ht hfr ha q hpc top no tw represented _ b C
    rw [goal]
    norm_num [count,targets]
  by_cases low : D.Represented (D.mark q.i)
  · apply empty_B q _ b C
    rw [goal]
    norm_num [sourceTarget,rep,eq,no,tw,low,targets]
  apply plain_triple_B reg hh Z w hw ht q hpc top no rep low _ b C
  rw [goal]
  norm_num [sourceTarget,rep,eq,no,tw,low,targets]

end Reservations.Selection.System.Transfer
#print axioms Reservations.Selection.System.Transfer.paid_upper_plain
