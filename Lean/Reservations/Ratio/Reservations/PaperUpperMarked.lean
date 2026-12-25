import Reservations.PaperPartnerOne

/-!
# Both source comparisons for a represented upper donor at equal top

Only the exceptional raw count of 2016 in the short branch needs
a record witness. The opposite-slot repair uses actual donor
geometry and imposes no extra hypothesis.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity Classical
set_option maxHeartbeats 2300000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J}

theorem paid_upper_marked (reg : D.Regular) (hh : D.Distinct)
    (Z : D.Family) (w : OwnerPlan Z) (hw : NeedsReadable w)
    (ht : TrianglesNeed w) (hfr : FullRegimeNeed w) (ha : AssignedSingletons w)
    (q : D.SinglePair j) (hpc : ¬D.pairedChild j) {raw : J → ℕ}
    (hz : Z j = .single q) (hn : w.numbers = tableNumbers Z reg hh raw)
    (eq : D.height (D.mark q.k) = D.ht q.i)
    (upper : D.Represented (D.mark q.k)) (rep : D.Represented (row q))
    (record : twice D (row q) → ¬D.Represented (D.mark q.i) → shortUpper q →
      ShortRecord q (raw j)) :
    paidBoth w q := by
  intro b C
  have top := D.height_top reg (hh.nz q.k)
  rw [eq] at top
  obtain ⟨p,hp,pk,_⟩ := selected_partner (b:=q.b) Z top upper (row_off q)
  obtain ⟨hα,hβ⟩ := targets_eq reg hh q hz hn
  simp only [sourceTarget,rep,not_true_eq_false,eq,lt_self_iff_false,upper,↓reduceIte] at hα hβ
  by_cases tw : twice D (row q)
  case neg =>
    simp only [tw,↓reduceIte] at hα hβ
    exact paid_partner_one reg hh Z w hw hfr ha hpc top pk hp rep hα hβ b C
  simp only [tw,↓reduceIte] at hα hβ
  by_cases L : D.Represented (D.mark q.i)
  · have ta := D.height_top reg (hh.nz q.i)
    rw [←twice_equal q reg hh pk tw L] at ta
    exact twin_bounds reg hh Z w q hpc top p pk hp ta L
      (by rw [hα];norm_num [L,targets]) (by rw [hβ];norm_num [L,targets]) b C
  simp only [L,↓reduceIte] at hα hβ
  obtain ⟨P⟩ := tw.pair
  have he := short_iff_partner reg hh pk P.top
  by_cases short : shortUpper q
  case neg =>
    have late := lt_of_not_ge (mt he.mpr short)
    have ta := partner_diagonal q pk P.top late
    exact ⟨late_plain_C reg hh Z w hw hfr q hpc top p pk hp ta L b C,
      late_plain_B q p reg hh Z w hw ht hpc top pk hp ta L P late
        (by rw [hβ];norm_num [short,targets]) b C⟩
  by_cases high : raw j = 2016
  · obtain ⟨R,rel⟩ := (record tw L short).orient high
    exact ⟨R.spare_C reg hh Z w hw ht hfr hpc top pk hp L rel
        (by rw [hα];norm_num [short,high,targets]) b C,
      R.spare_B reg hh Z w hw ht hfr hpc top pk hp L rel
        (by rw [hβ];norm_num [short,high,targets]) b C⟩
  by_cases same : oppositeLow q
  · exact repaired_short reg hh Z w hw hfr hpc top pk hp L same
      (by rw [hα];norm_num [short,high,same,targets])
      (by rw [hβ];norm_num [short,high,same,targets]) b C
  have lt : D.ht p.i < D.ht P.k := by
    refine (he.mp short).lt_of_ne fun bad => ?_
    have rowTop := P.top
    rw [←bad] at rowTop
    have lo : D.Below (D.ht p.i) (D.mark q.i) := by
      rw [←cancel_right (mark_row q pk)]
      exact D.translate _ rowTop _
    exact (twice_below q reg hh pk tw).not_gt (D.lower_top (D.height_top reg (hh.nz q.i)) lo)
  exact separate_short reg hh Z w hw hfr hpc top pk hp L P lt same
    (by rw [hα];norm_num [short,high,same,targets])
    (by rw [hβ];norm_num [short,high,same,targets]) b C

end Reservations.Selection.System.Transfer
#print axioms Reservations.Selection.System.Transfer.paid_upper_marked
