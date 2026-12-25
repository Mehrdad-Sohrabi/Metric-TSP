import Reservations.PaperLowAnomalyB

/-!
# All B comparisons for a represented unpaired free lower donor

For the exceptional record the only additional geometric input
is the witnessed equation a=H+K. The no-paired-triple hypothesis is
the direct consequence of the child law in TypeTwoEvents.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 1800000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J} {q : D.SinglePair j} {Z : D.Family}

theorem LowPanel.represented_B (S : LowPanel q) (reg : D.Regular) (hh : D.Distinct)
    (w : OwnerPlan Z) (noPair : NoPairedTriple D)
    (hpc : ¬D.pairedChild j) (yes : D.Represented (D.mark q.i))
    (upper : D.Represented (D.mark q.k)) (hβ : (w.numbers j).β ≤ 72)
    (b C : Bool) : bSide w q b C := by
  obtain ⟨p,hp,pk,_,code⟩ := S.selected hh Z noPair upper
  by_cases ex : S.exceptional
  · exact S.special_B reg hh w ex hpc yes hp pk hβ b C
  let Y : Mask A → ℝ := fun x => 1/2 * ind (S.hit 1 x)
  have read : D.Earlier (D.ht S.k) Y := by
    intro n hn x
    simp only [Y,S.read_hit 1 n hn x]
  have mass : D.E 0 (fun x => lowMask q 1 x * Y x) = 1/32 := by
    simp only [Y,mul_left_comm (lowMask q 1 _) (1/2)]
    rw [D.E_mul,S.hit_mass reg hh ex]
    norm_num
  exact S.B_price reg hh w hpc yes Y (fun _ => mul_nonneg (by norm_num) (ind_nonneg _))
    read (S.offer_hit w hp pk code (.inr ⟨rfl,rfl⟩)) mass.ge (by linarith) b C

theorem low_free_B (reg : D.Regular) (hh : D.Distinct) (w : OwnerPlan Z)
    (hw : NeedsReadable w) (ht : TrianglesNeed w) (hfr : FullRegimeNeed w)
    (noPair : NoPairedTriple D) (q : D.SinglePair j)
    (hpc : ¬D.pairedChild j) {raw : J → ℕ}
    (hz : Z j = .single q) (hn : w.numbers = tableNumbers Z reg hh raw)
    (rep : D.Represented (row q)) (lt : D.ht q.i < D.height (D.mark q.k))
    (off : ¬paired q) (yes : D.Represented (D.mark q.i))
    (record : twice D (row q) → LowRecord q (raw j))
    (b C : Bool) : bSide w q b C := by
  obtain ⟨S⟩ := low_panel reg hh q lt off rep
  have hβ := (targets_eq reg hh q hz hn).2
  simp only [sourceTarget,rep,not_true_eq_false,lt,off,yes,↓reduceIte] at hβ
  by_cases tw : twice D (row q)
  · obtain ⟨P⟩ := tw.pair
    have no := P.low_no hh (P.lk reg hh lt) off
    by_cases high : raw j = 1760
    · obtain ⟨R,eq,_⟩ := record tw high
      exact R.reserve_B reg hh w hw ht hfr hpc yes (R.lk reg hh lt) off eq
        (by rw [hβ];norm_num [tw,high,targets]) b C
    exact S.plain_B reg hh w hw hfr no hpc yes (by rw [hβ];norm_num [tw,high,no,targets]) b C
  by_cases upper : D.Represented (D.mark q.k)
  · by_cases anomaly : lowAnomaly q
    · have one : number (Z q.i).code = 100 := by
        cases Z q.i with
        | empty no => exact (no yes).elim
        | single p => exact code_single p anomaly.1.2
        | double p => exact (anomaly.1.1 p.double).elim
      exact S.represented_B76 reg hh w noPair hpc one upper
        (by rw [hβ];norm_num [tw,upper,anomaly,targets]) b C
    exact S.represented_B reg hh w noPair hpc yes upper
      (by rw [hβ];norm_num [tw,upper,anomaly,targets]) b C
  exact S.plain_B reg hh w hw hfr upper hpc yes (by rw [hβ];norm_num [tw,upper,targets]) b C

end Reservations.Selection.System.Transfer
#print axioms Reservations.Selection.System.Transfer.low_free_B
