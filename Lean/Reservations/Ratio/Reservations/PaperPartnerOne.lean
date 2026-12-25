import Reservations.PaperPivotPlain

/-!
# Residual rows with one representation and a represented upper mark

The trichotomy compares the witness index to the residual top. At
equality the lower mark has strictly earlier top, so the lower
orientation average is available without any overlap assumption.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 1800000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J} {q : D.SinglePair j} {p : D.SinglePair q.k}

omit [Fintype J] in
theorem short_iff_partner (reg : D.Regular) (hh : D.Distinct)
    (pk : p.k = q.i) {m : ℕ} (top : D.Top m (row q)) :
    shortUpper q ↔ D.ht p.i ≤ m := by
  have height := D.unique_top (D.height_top reg (row_nz q hh)) top
  constructor
  · rintro ⟨r,_,h⟩
    have he := D.one_unique hh p.single p.earlier r.earlier
      (p.pair.trans (add_comm _ _)) (r.pair.trans (add_comm _ _))
    rwa [he.2.2.1,←height]
  intro e
  exact ⟨p,pk,by rwa [height]⟩

theorem pivot_both (reg : D.Regular) (hh : D.Distinct)
    (Z : D.Family) (w : OwnerPlan Z) (hw : NeedsReadable w)
    (hfr : FullRegimeNeed w) (ha : AssignedSingletons w) (hpc : ¬D.pairedChild j)
    (top : D.Top (D.ht q.i) (D.mark q.k)) (pk : p.k = q.i) (hp : Z q.k = .single p)
    (rowTop : D.Top (D.ht p.i) (row q))
    (hα : (w.numbers j).α ≤ 336)
    (hβ : (w.numbers j).β ≤ 64)
    (hβ' : D.Represented (D.mark q.i) → (w.numbers j).β ≤ 32)
    (b C : Bool) : cSide w q b C ∧ bSide w q b C := by
  have lo : D.Below (D.ht p.i) (D.mark q.i) := by
    rw [←cancel_right (mark_row q pk)]
    exact D.translate _ rowTop _
  by_cases rep : D.Represented (D.mark q.i)
  · refine ⟨?_,partner_basic_B reg hh Z w q hpc top p pk hp (hβ' rep) b C⟩
    cases e : Z q.i with
    | empty no => exact (no rep).elim
    | single h => exact pivot_single_C reg hh Z w hpc top pk hp lo h e hα b C
    | double h => exact pivot_double_C reg hh Z w hpc top pk hp lo h e hα b C
  refine ⟨pivot_plain_C reg hh Z w hw hfr ha hpc top pk hp rowTop lo rep hα b C,?_⟩
  have ta := D.height_top reg (hh.nz q.i)
  by_cases mark : ∃ M, D.ht M = D.height (D.mark q.i)
  · obtain ⟨M,he⟩ := mark
    rw [←he] at ta
    exact free_marked_B reg hh Z w hw hfr q hpc top rep rowTop ta (D.lower_top ta lo) hβ b C
  push Not at mark
  exact free_plain_B reg hh Z w hw ha q hpc top rep rowTop ta (D.lower_top ta lo) mark b C

theorem paid_partner_one (reg : D.Regular) (hh : D.Distinct)
    (Z : D.Family) (w : OwnerPlan Z) (hw : NeedsReadable w)
    (hfr : FullRegimeNeed w) (ha : AssignedSingletons w) (hpc : ¬D.pairedChild j)
    (top : D.Top (D.ht q.i) (D.mark q.k)) (pk : p.k = q.i) (hp : Z q.k = .single p)
    (rep : D.Represented (row q))
    (hα : (w.numbers j).α =
      (if D.Represented (D.mark q.i) then targets 336 32
       else if shortUpper q then targets 336 64 else targets 448 32).α)
    (hβ : (w.numbers j).β =
      (if D.Represented (D.mark q.i) then targets 336 32
       else if shortUpper q then targets 336 64 else targets 448 32).β)
    (b C : Bool) : cSide w q b C ∧ bSide w q b C := by
  obtain ⟨k,t,d,e,lt,h⟩ := rep
  have kt := D.repr_top d e lt h
  have he := short_iff_partner reg hh pk kt
  rcases lt_trichotomy (D.ht p.i) (D.ht k) with early|same|late
  · have short := he.mpr early.le
    let S : ShortPanel q p := ⟨k,t,d,e,lt,early,h⟩
    by_cases L : D.Represented (D.mark q.i)
    · exact ⟨S.marked_C reg hh Z w hpc top pk hp L (by rw [hα];norm_num [L,targets]) b C,
        partner_basic_B reg hh Z w q hpc top p pk hp (by rw [hβ];norm_num [L,targets]) b C⟩
    exact ⟨S.plain_C reg hh Z w hw hfr hpc top pk hp L
        (.inl (by rw [hα];norm_num [L,short,targets])) b C,
      S.plain_B reg hh Z w hw hfr hpc top pk hp L (by rw [hβ];norm_num [L,short,targets]) b C⟩
  · have short := he.mpr same.le
    rw [←same] at kt
    apply pivot_both reg hh Z w hw hfr ha hpc top pk hp kt _ _ _ b C
    · rw [hα];by_cases L : D.Represented (D.mark q.i) <;> norm_num [L,short,targets]
    · rw [hβ];by_cases L : D.Represented (D.mark q.i) <;> norm_num [L,short,targets]
    intro L
    rw [hβ];norm_num [L,targets]
  have ta := partner_diagonal q pk kt late
  by_cases L : D.Represented (D.mark q.i)
  · exact twin_bounds reg hh Z w q hpc top p pk hp ta L
      (by rw [hα];norm_num [L,targets]) (by rw [hβ];norm_num [L,targets]) b C
  have long := mt he.mp late.not_ge
  exact ⟨late_plain_C reg hh Z w hw hfr q hpc top p pk hp ta L b C,
    partner_basic_B reg hh Z w q hpc top p pk hp (by rw [hβ];norm_num [L,long,targets]) b C⟩

end Reservations.Selection.System.Transfer
