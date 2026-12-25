import Reservations.PaperStopPair
import Reservations.PaperZeroAll

/-!
# Turning the positive homogeneous witness estimate into the count 35

If one equation is fresh and the second costs at most the certified
conditional loss, the mark's collapse probability is at most 15/256.
The count 35 is the downward rounding of 35.2 in the signed table.
-/
noncomputable section
namespace Reservations.Selection.System.SelectiveScan
open Finset Parity TSPGap Classical
set_option maxHeartbeats 1700000
variable {I J A Ω : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype Ω] [Fintype J] (M : D.SelectiveScan Ω)

def EitherStop {j : J} (q : D.SinglePair j) (t : J) (c : Bool) : Prop :=
  ∀ ω, D.Stops (M.tests ω) q.k q.c t c ∨ D.Stops (M.tests ω) q.i q.b t c

theorem fresh_fixed (hh : D.Distinct) (g : D.Regular) {j t v : J} {c : Bool} {d : A}
    (q : D.SinglePair j) (below : D.ht t < D.ht q.i) (stop : M.EitherStop q t c)
    (fresh : D.ht t ≤ D.height (D.mark v)) (low : D.Below (D.height (D.mark v)) d)
    (same : ∀ x, miss (D.mark q.k) x * miss (D.mark q.i) x = miss (D.mark v) x * miss d x)
    (ω : Ω) :
    4 * D.collapseR (D.paperRule (M.tests ω)) j +
      D.E 0 (fun x => miss d x * D.massR (D.paperRule (M.tests ω)) x (D.value t c)) /
        (2*samples J) ≤ 1/4 := by
  let ok := D.paperRule (M.tests ω)
  have hm := D.height_top g (hh.nz v)
  have mn := D.lower_top hm (D.mark_below v)
  have early : D.Earlier (D.height (D.mark v))
      (fun x => miss d x * D.massR ok x (D.value t c)) := by
    intro l hl x
    exact congrArg₂ (· * ·) (D.earlier_miss low l hl x)
      (D.earlier_massR ok t (D.top t c) l (fresh.trans hl) x)
  have E : D.E 0 (fun x => 4 * D.massR ok x (D.mark j) +
      miss (D.mark v) x * (miss d x * D.massR ok x (D.value t c))) ≤
      D.E 0 (fun x => miss (D.mark q.k) x * miss (D.mark q.i) x * samples J) := by
    apply D.ev_mono 0 (fun _ => fair)
    intro x
    rw [← mul_assoc (miss (D.mark v) _),← same]
    exact D.stop_pair (M.tests ω) (M.descent ω) q below (stop ω) x
  rw [D.E_add,D.E_mul,D.fair_draw hm mn early,D.E_mul',
    D.fair_two hh g.complete (D.ht_ne q.earlier)] at E
  have ha := q.pair.trans (add_comm _ _)
  have top := D.repr_top q.c q.b q.earlier ha
  have hS := samples_pos (J := J)
  unfold collapseR lossR
  rw [D.fair_draw top (D.bound q.k) (D.earlier_massR _ q.k top)]
  unfold ok at E
  field_simp
  linarith only [E]

theorem fresh_count (hh : D.Distinct) (g : D.Regular) {j t v : J} {c : Bool} {d : A}
    (q : D.SinglePair j) (below : D.ht t < D.ht q.i) (stop : M.EitherStop q t c)
    (fresh : D.ht t ≤ D.height (D.mark v)) (low : D.Below (D.height (D.mark v)) d)
    (same : ∀ x, miss (D.mark q.k) x * miss (D.mark q.i) x = miss (D.mark v) x * miss d x)
    (cost : samples J / 32 ≤ M.zeroMass t c d) :
    M.loss j ≤ 1/16 - 35/(4*16384*(Signed.T:ℝ)) := by
  have hS := samples_pos (J := J)
  have tot : 4 * M.loss j + M.zeroMass t c d/(2*samples J) ≤ 1/4 := by
    rw [loss,zeroMass,mul_sum,sum_div,← sum_add_distrib]
    calc
      _ ≤ ∑ ω, M.w ω * (1/4) := by
        apply sum_le_sum
        intro ω _
        rw [mul_left_comm,mul_div_assoc,←mul_add]
        exact mul_le_mul_of_nonneg_left (M.fresh_fixed hh g q below stop fresh low same ω)
          (M.nonnegative ω)
      _ = 1/4 := by rw [←sum_mul,M.unit,one_mul]
  have pay : 1/64 ≤ M.zeroMass t c d/(2*samples J) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * samples J)).mpr
    linarith only [cost]
  norm_num [Signed.T]
  linarith only [tot,pay]

theorem free_cost (hh : D.Distinct) (g : D.Regular) (S : M.Shapes) (t : J) (c : Bool)
    {i : J} (fresh : D.ht t ≤ D.height (D.mark i)) :
    samples J / 32 ≤ M.zeroMass t c (D.mark i) := by
  have ht := D.height_top g (hh.nz i)
  have bound := D.lower_top ht (D.mark_below i)
  have hS := samples_pos (J := J)
  have eq : M.zeroMass t c (D.mark i) = M.picked t c * (samples J / 2) := by
    rw [zeroMass,picked,sum_mul]
    apply sum_congr rfl
    intro ω _
    rw [D.fair_draw ht bound (D.earlier_mono (D.earlier_massR _ t (D.top t c)) fresh),pickedR]
    field_simp
  rw [eq]
  have lower : 15/128 ≤ M.picked t c := M.accepted hh g S t c
  linarith only [mul_le_mul_of_nonneg_right lower hS.le,hS]

end Reservations.Selection.System.SelectiveScan
