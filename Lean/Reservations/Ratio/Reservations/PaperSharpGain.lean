import Reservations.PaperSharpTopology

/-!
# The paired-mark gains from an improved lower-slot estimate

The same weighted estimates are used for both designations.
Keeping the sharper lower-slot term gives 35/256 when the two
marks are separated and 36/256 when no opposite test is postponed.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity TSPGap Classical
set_option maxHeartbeats 1750000
variable {I J A Ω : Type} [AddCommGroup A] [Module F A] (D : System I J A)
variable [Fintype J]

theorem sharp_avg_side (b : Bool) (hh : D.Distinct) (complete : D.Coordinates) {Ω : Type} [Fintype Ω]
    (w : Ω → ℝ) (Tf : Ω → PaperTests J A) (hw : ∀ ω, 0 ≤ w ω)
    (Δ : Ω → D.DescentM) (hopp : ∀ ω j b, (Δ ω).red j b ⊆ (Tf ω).opp j b) {j : J}
    (q : D.SinglePair j)
    (hu : ∀ ω, ({D.value q.k q.c} : Finset A) ∈ (Tf ω).excl j)
    (hA : ∀ ω, ({D.value q.i q.b} : Finset A) ∈ (Tf ω).excl j)
    (hmark : D.Below (D.ht q.i) (D.mark q.k))
    (hex : ∀ ω, ∀ S ∈ (Tf ω).excl q.k, ∀ v ∈ S, D.Below (D.ht q.i) v)
    (hwit : ∀ ω, ∀ w ∈ (Tf ω).wit q.k q.c, D.Below (D.ht q.i) w)
    (hZ : D.SharpBoundZ w Tf q.i q.b (D.mark q.k)) :
    (2 * D.hgX w Tf q + D.hgY w Tf q) / 16 + 7/128 - D.hgCh w Tf q ≤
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
  -- the `Z` part: `SharpBoundZ` is `7 S ≤ 128 Σ w E[(1 − I_i) massR a]`
  have hZ' : (7:ℝ)/128 ≤ ∑ ω, w ω * (D.E 0 (fun x => (1 - miss (D.mark q.k) x) *
      D.massR (D.paperRule (Tf ω)) x (D.value q.i q.b)) / samples J) := by
    unfold SharpBoundZ at hZ
    have e : ∑ ω, w ω * (D.E 0 (fun x => (1 - miss (D.mark q.k) x) *
        D.massR (D.paperRule (Tf ω)) x (D.value q.i q.b)) / samples J) =
        (∑ ω, w ω * D.E 0 (fun x => (1 - miss (D.mark q.k) x) *
          D.massR (D.paperRule (Tf ω)) x (D.value q.i q.b))) / samples J := by
      rw [sum_div]
      exact sum_congr rfl fun ω _ => by ring
    rw [e, le_div_iff₀ hS]
    linarith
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


theorem sharp_Y_avg {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (Tf : Ω → PaperTests J A)
    (hw : ∀ ω, 0 ≤ w ω) {j : J} (q : D.SinglePair j)
    (hY : D.SharpBoundZ w Tf q.k q.c (D.mark q.i)) :
    (7:ℝ)/16 ≤ D.hgY w Tf q := by
  have hS := samples_pos (J := J)
  unfold SharpBoundZ at hY
  have : ∑ ω, w ω * (8 * D.E 0 (fun x => (1 - miss (D.mark q.i) x) *
      D.massR (D.paperRule (Tf ω)) x (D.value q.k q.c)) / samples J) ≤ D.hgY w Tf q :=
    sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (D.hg_Y_ge (Tf ω) q) (hw ω)
  have e : ∑ ω, w ω * (8 * D.E 0 (fun x => (1 - miss (D.mark q.i) x) *
      D.massR (D.paperRule (Tf ω)) x (D.value q.k q.c)) / samples J) =
      8 * (∑ ω, w ω * D.E 0 (fun x => (1 - miss (D.mark q.i) x) *
        D.massR (D.paperRule (Tf ω)) x (D.value q.k q.c))) / samples J := by
    rw [mul_sum, sum_div]; exact sum_congr rfl fun ω _ => by ring
  rw [e] at this
  have h3 : (7:ℝ)/16 ≤ 8 * (∑ ω, w ω * D.E 0 (fun x => (1 - miss (D.mark q.i) x) *
      D.massR (D.paperRule (Tf ω)) x (D.value q.k q.c))) / samples J := by
    rw [le_div_iff₀ hS]; linarith
  linarith

namespace SelectiveScan
variable {D} [Fintype Ω] (M : D.SelectiveScan Ω)

theorem net_sharp_avg (hh : D.Distinct) (g : D.Regular) (S : M.Shapes)
    {j : J} (q : D.SinglePair j) {r : ℝ}
    (hz : D.SharpBoundZ M.w M.tests q.i q.b (D.mark q.k))
    (hcost : ∀ ω, ∃ V, D.NetPrice (M.tests ω) q V r) (b : Bool) :
    r + 7/128 ≤ M.gain j b := by
  let Z := fun ω => D.E 0 (fun x => (1 - miss (D.mark q.k) x) *
    D.massR (D.paperRule (M.tests ω)) x (D.value q.i q.b))
  change 7*samples J ≤ 128*∑ ω, M.w ω * Z ω at hz
  have h : 7/128 ≤ (∑ ω, M.w ω * Z ω)/samples J := by
    rw [le_div_iff₀ samples_pos]
    linarith only [hz]
  calc
    r + 7/128 ≤ r + (∑ ω, M.w ω * Z ω)/samples J := add_le_add_right h _
    _ = ∑ ω, M.w ω * (r + Z ω / samples J) := by
      simp only [mul_add,sum_add_distrib,←sum_mul,M.unit,one_mul,←mul_div_assoc,
        ←sum_div]
    _ ≤ M.gain j b := by
      apply sum_le_sum
      intro ω _
      obtain ⟨V,hV⟩ := hcost ω
      exact mul_le_mul_of_nonneg_left
        (D.net_price hh g _ (M.descent ω) q (S.upper _ q ω) (S.lower _ q ω) V hV b)
        (M.nonnegative ω)

theorem sharp_free (hh : D.Distinct) (g : D.Regular) (S : M.Shapes)
    {j : J} (q : D.SinglePair j) (hl : D.height (D.mark q.k) < D.ht q.i)
    (early : M.EarlyTests q) (no : ∀ ω, D.hgG (M.tests ω) q.k q.i q.c = 0)
    (hz : D.SharpBoundZ M.w M.tests q.i q.b (D.mark q.k))
    (b : Bool) :
    15/256 + D.hgY M.w M.tests q / 16 + 7/128 ≤ M.gain j b := by
  have ht := D.height_top g (hh.nz q.k)
  have below : D.Below (D.ht q.i) (D.mark q.k) := fun l hk => ht.1 l (by omega)
  obtain ⟨_,hY⟩ := D.hg_hom_pair hh g.complete M.w M.tests M.nonnegative M.unit
    M.descent S.singles S.doubles S.unrep q
  have avg := D.sharp_avg_side b hh g.complete M.w M.tests M.nonnegative
    (fun ω => (M.descent ω).toDescentM) (fun ω => (M.descent ω).hopp)
    q (S.upper j q) (S.lower j q) below early.excl early.wit hz
  have C := D.hg_charge_avg hh g.complete M.w M.tests M.nonnegative q ht hl
    (fun ω => D.hg_opp_low M.w M.tests M.descent S.singles S.doubles S.unrep q.k q.c ω)
  obtain ⟨X,_⟩ := D.hg_XY_avg M.w M.tests M.nonnegative q (M.accepted hh g S) hY
  simp only [no,Nat.cast_zero,zero_div,mul_zero,sum_const_zero] at C
  unfold gain
  linarith only [avg,C,X]

theorem sharp_late (hh : D.Distinct) (g : D.Regular) (S : M.Shapes)
    {j : J} (q : D.SinglePair j) (hl : D.height (D.mark q.k) < D.ht q.i)
    (hr : D.Represented (D.mark q.k)) (postponed : ∃ ω, D.hgG (M.tests ω) q.k q.i q.c ≠ 0)
    (noncomp : ¬ D.Complementary q) (hz : D.SharpBoundZ M.w M.tests q.i q.b (D.mark q.k))
    (b : Bool) : 35/256 ≤ M.gain j b := by
  have price : ∀ ω, ∃ W, D.NetPrice (M.tests ω) q W (21/256) := by
    intro ω
    by_cases hd : D.Double q.k
    · obtain ⟨p,tab⟩ := S.doubles q.k q.c hd
      exact D.net_double hh g M.tests M.w M.descent q p hl tab postponed ω noncomp (Or.inl le_rfl)
    obtain ⟨p,hp⟩ := S.singles q.k q.c hd hr
    exact D.net_single hh g _ (M.descent ω) q hl p (hp ω) noncomp (Or.inl le_rfl)
  linarith only [M.net_sharp_avg hh g S q hz price b]

end SelectiveScan
end Reservations.Selection.System
