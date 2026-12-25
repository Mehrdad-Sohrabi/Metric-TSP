import Reservations.PaperCases

/-!
# The refined Z term in the high-witness calculation in §13

When the lower witness's mark is unrepresented, retaining its full
9/128 bound gains six units of 1/256 in the charged comparison.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity TSPGap Classical
set_option maxHeartbeats 1700000
variable {I J A : Type} [AddCommGroup A] [Module F A] (D : System I J A)
variable [Fintype J]

theorem hg_avg_strong (b : Bool) (hh : D.Distinct) (complete : D.Coordinates) {Ω : Type} [Fintype Ω]
    (w : Ω → ℝ) (Tf : Ω → PaperTests J A) (hw : ∀ ω, 0 ≤ w ω)
    (Δ : Ω → D.DescentM) (hopp : ∀ ω j b, (Δ ω).red j b ⊆ (Tf ω).opp j b) {j : J}
    (q : D.SinglePair j)
    (hu : ∀ ω, ({D.value q.k q.c} : Finset A) ∈ (Tf ω).excl j)
    (hA : ∀ ω, ({D.value q.i q.b} : Finset A) ∈ (Tf ω).excl j)
    (hmark : D.Below (D.ht q.i) (D.mark q.k))
    (hex : ∀ ω, ∀ S ∈ (Tf ω).excl q.k, ∀ v ∈ S, D.Below (D.ht q.i) v)
    (hwit : ∀ ω, ∀ w ∈ (Tf ω).wit q.k q.c, D.Below (D.ht q.i) w)
    (hZ : ∀ ω, 9 * samples J ≤ 128 * D.E 0 (fun x =>
      (1 - miss (D.mark q.k) x) * D.massR (D.paperRule (Tf ω)) x (D.value q.i q.b)))
    (unit : ∑ ω, w ω = 1) :
    (2 * D.hgX w Tf q + D.hgY w Tf q) / 16 + 9/128 - D.hgCh w Tf q ≤
      ∑ ω, w ω * D.gainRb (D.paperRule (Tf ω)) j b := by
  have hS := samples_pos (J := J)
  have key : ∀ ω, w ω * ((2 * (2 * D.E 0 (fun x => miss (D.mark q.k) x *
          ∑ s, ind (D.hgD (Tf ω) x s q.k q.i q.c)) / samples J) +
        4 * D.E 0 (fun x => miss (D.mark q.k) x * (1 - miss (D.mark q.i) x) *
          ∑ s, ind (D.hgD (Tf ω) x s q.k q.i q.c)) / samples J) / 16 +
      D.E 0 (fun x => (1 - miss (D.mark q.k) x) *
        D.massR (D.paperRule (Tf ω)) x (D.value q.i q.b)) / samples J -
      D.E 0 (fun x => ∑ s, miss (D.mark q.k) x * ind (D.hgD (Tf ω) x s q.k q.i q.c) *
        D.hgC (Tf ω) x s q.k q.i q.c *
        (1 - ind (D.FallsR (D.paperRule (Tf ω)) x s (D.value q.i q.b)))) / (2 * samples J))
      ≤ w ω * D.gainRb (D.paperRule (Tf ω)) j b := fun ω =>
    mul_le_mul_of_nonneg_left (D.hg_xyz_side b hh complete (Tf ω) (Δ ω) (hopp ω) q (hu ω) (hA ω)
      (fun x s => ind (D.hgD (Tf ω) x s q.k q.i q.c))
      (fun x s => D.hgC (Tf ω) x s q.k q.i q.c)
      (fun _ _ => ind_nonneg _) (fun x s => D.hgD_flip (Tf ω) x s q.k q.i q.c)
      (fun x s => D.hg_acc (Tf ω) x s q.c q.earlier.le hmark (hex ω) (hwit ω))) (hw ω)
  have hsum := sum_le_sum fun ω (_ : ω ∈ (univ : Finset Ω)) => key ω
  have hZ' : (9:ℝ)/128 ≤ ∑ ω, w ω * (D.E 0 (fun x => (1 - miss (D.mark q.k) x) *
        D.massR (D.paperRule (Tf ω)) x (D.value q.i q.b)) / samples J) := by
    apply mix_lowerP w _ _ hw unit
    intro ω
    rw [le_div_iff₀ hS]
    linarith only [hZ ω]
  have e2 : ∑ ω, w ω * ((2 * (2 * D.E 0 (fun x => miss (D.mark q.k) x *
          ∑ s, ind (D.hgD (Tf ω) x s q.k q.i q.c)) / samples J) +
        4 * D.E 0 (fun x => miss (D.mark q.k) x * (1 - miss (D.mark q.i) x) *
          ∑ s, ind (D.hgD (Tf ω) x s q.k q.i q.c)) / samples J) / 16 +
      D.E 0 (fun x => (1 - miss (D.mark q.k) x) *
        D.massR (D.paperRule (Tf ω)) x (D.value q.i q.b)) / samples J -
      D.E 0 (fun x => ∑ s, miss (D.mark q.k) x * ind (D.hgD (Tf ω) x s q.k q.i q.c) *
        D.hgC (Tf ω) x s q.k q.i q.c *
        (1 - ind (D.FallsR (D.paperRule (Tf ω)) x s (D.value q.i q.b)))) / (2 * samples J)) =
      (2 * D.hgX w Tf q + D.hgY w Tf q) / 16 +
        ∑ ω, w ω * (D.E 0 (fun x => (1 - miss (D.mark q.k) x) *
          D.massR (D.paperRule (Tf ω)) x (D.value q.i q.b)) / samples J) - D.hgCh w Tf q := by
    unfold hgX hgY hgCh
    rw [mul_sum, ← sum_add_distrib, sum_div, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun ω _ => by ring
  rw [e2] at hsum
  linarith


namespace SelectiveScan
variable {D} {Ω : Type} [Fintype Ω] (M : D.SelectiveScan Ω)

theorem high_unrep_lower (hh : D.Distinct) (g : D.Regular) (S : M.Shapes)
    {j : J} (q : D.SinglePair j) (hl : D.height (D.mark q.k) < D.ht q.i)
    (early : M.EarlyTests q) (hr : ¬D.Represented (D.mark q.i)) (b : Bool) :
    (2 * D.hgX M.w M.tests q + D.hgY M.w M.tests q) / 16 + 9/128 -
      D.hgCh M.w M.tests q ≤ M.gain j b := by
  have ht := D.height_top g (hh.nz q.k)
  have below : D.Below (D.ht q.i) (D.mark q.k) := fun l hk => ht.1 l (by omega)
  apply D.hg_avg_strong b hh g.complete M.w M.tests M.nonnegative
    (fun ω => (M.descent ω).toDescentM) (fun ω => (M.descent ω).hopp)
    q (S.upper j q) (S.lower j q) below early.excl early.wit _ M.unit
  intro ω
  obtain ⟨hw,hex,hop,hd⟩ := S.unrep q.i q.b hr ω
  let P := M.descent ω
  exact D.accept_unrep_hom_sharp hh g.complete _ (D.claim3EstOpen_descP hh g.complete P)
    P.toDescentM P.hopp q.i q.b hr hw hex hop hd (D.mark_below q.k) (hh.nz q.k)
    (fun h => q.earlier.ne (congrArg D.ht (hh.inj h).symm))

theorem high_unrep_free (hh : D.Distinct) (g : D.Regular) (S : M.Shapes)
    {j : J} (q : D.SinglePair j) (hl : D.height (D.mark q.k) < D.ht q.i)
    (early : M.EarlyTests q) (hr : ¬D.Represented (D.mark q.i))
    (hg : ∀ ω, D.hgG (M.tests ω) q.k q.i q.c = 0) (b : Bool) :
    39/256 ≤ M.gain j b := by
  have ht := D.height_top g (hh.nz q.k)
  obtain ⟨_,hY⟩ := D.hg_hom_pair hh g.complete M.w M.tests M.nonnegative M.unit
    M.descent S.singles S.doubles S.unrep q
  have avg := M.high_unrep_lower hh g S q hl early hr b
  have C := D.hg_charge_avg hh g.complete M.w M.tests M.nonnegative q ht hl
    (fun ω => D.hg_opp_low M.w M.tests M.descent S.singles S.doubles S.unrep q.k q.c ω)
  obtain ⟨X,Y⟩ := D.hg_XY_avg M.w M.tests M.nonnegative q (M.accepted hh g S) hY
  simp only [hg,Nat.cast_zero,zero_div,mul_zero,sum_const_zero] at C
  linarith only [avg,X,Y,C]

end SelectiveScan
end Reservations.Selection.System
