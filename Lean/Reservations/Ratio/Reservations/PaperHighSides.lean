import Reservations.HighGainHom
import Reservations.PaperExclusion112

/-!
# The high witness comparison on both designations in §13

This is the weighted inequality of `HighGainXYZ` and `HighGainCanon`,
with the joint saving measured on either designation. A different
reduced opposite list may be used on the partner.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity TSPGap Classical
set_option maxHeartbeats 1650000
variable {I J A : Type} [AddCommGroup A] [Module F A] (D : System I J A) [Fintype J]

theorem hg_xyz_side (b : Bool) (hh : D.Distinct) (complete : D.Coordinates) (T : PaperTests J A)
    (Δ : D.DescentM) (hopp : ∀ j b, Δ.red j b ⊆ T.opp j b) {j : J} (q : D.SinglePair j)
    (hu : ({D.value q.k q.c} : Finset A) ∈ T.excl j)
    (hA : ({D.value q.i q.b} : Finset A) ∈ T.excl j)
    (Dv C : Mask A → (J → Bool) → ℝ)
    (hD0 : ∀ x s, 0 ≤ Dv x s) (hflip : ∀ x s, Dv x (flip q.i s) = Dv x s)
    (hacc : ∀ x s, miss (D.mark q.k) x * Dv x s * (1 - C x s) ≤
      ind (D.AllowedAt (D.paperRule T) x s q.k q.c)) :
    (2 * (2 * D.E 0 (fun x => miss (D.mark q.k) x * ∑ s, Dv x s) / samples J) +
        4 * D.E 0 (fun x => miss (D.mark q.k) x * (1 - miss (D.mark q.i) x) * ∑ s, Dv x s) /
          samples J) / 16 +
      D.E 0 (fun x => (1 - miss (D.mark q.k) x) *
        D.massR (D.paperRule T) x (D.value q.i q.b)) / samples J -
      D.E 0 (fun x => ∑ s, miss (D.mark q.k) x * Dv x s * C x s *
        (1 - ind (D.FallsR (D.paperRule T) x s (D.value q.i q.b)))) / (2 * samples J)
    ≤ D.gainRb (D.paperRule T) j b := by
  have hS := samples_pos (J := J)
  have ha : D.mark j = D.value q.k q.c + D.value q.i q.b := q.pair.trans (add_comm _ _)
  have h1 := D.witness_gainRE hh complete T b q.earlier ha hu hA
  -- the collapse of the mark: the fresh top bit
  have htop : D.Top (D.ht q.k) (D.mark j) := D.repr_top q.c q.b q.earlier ha
  have hkn : D.ht q.k < D.n := lt_trans q.below (D.bound j)
  have hcol : D.collapseR (D.paperRule T) j =
      D.E 0 (fun x => D.massR (D.paperRule T) x (D.mark j)) / samples J := by
    unfold collapseR lossR
    rw [D.fair_draw htop hkn (D.earlier_massR _ q.k htop)]
    ring
  -- integrate the pointwise bound
  have hint := D.ev_mono 0 (fun _ => fair) D.n
    (D.hg_point Δ T hopp q Dv C hD0 hflip hacc)
  change D.E 0 _ ≤ D.E 0 _ at hint
  rw [D.E_sub, D.E_add, D.E_add, D.E_sub, D.E_mul] at hint
  unfold pickedR at h1
  rw [hcol] at h1
  -- the left side in the stated form
  have hL1 : D.E 0 (fun x => miss (D.mark q.k) x * (1 - miss (D.mark q.i) x / 2) *
      (∑ s, Dv x s) / 2) =
      (D.E 0 (fun x => miss (D.mark q.k) x * ∑ s, Dv x s) +
        D.E 0 (fun x => miss (D.mark q.k) x * (1 - miss (D.mark q.i) x) * ∑ s, Dv x s)) / 4 := by
    rw [← D.E_add, ← D.E_div]
    congr 1
    funext x
    ring
  have hL2 : D.E 0 (fun x => (∑ s, miss (D.mark q.k) x * Dv x s * C x s *
      (1 - ind (D.FallsR (D.paperRule T) x s (D.value q.i q.b)))) / 2) =
      D.E 0 (fun x => ∑ s, miss (D.mark q.k) x * Dv x s * C x s *
        (1 - ind (D.FallsR (D.paperRule T) x s (D.value q.i q.b)))) / 2 := D.E_div _ _ _
  rw [hL1, hL2] at hint
  set S := samples J
  set E1 := D.E 0 (fun x => miss (D.mark q.k) x * ∑ s, Dv x s)
  set E2 := D.E 0 (fun x => miss (D.mark q.k) x * (1 - miss (D.mark q.i) x) * ∑ s, Dv x s)
  set EZ := D.E 0 (fun x => (1 - miss (D.mark q.k) x) *
    D.massR (D.paperRule T) x (D.value q.i q.b))
  set EC := D.E 0 (fun x => ∑ s, miss (D.mark q.k) x * Dv x s * C x s *
    (1 - ind (D.FallsR (D.paperRule T) x s (D.value q.i q.b))))
  set Ep := D.E 0 (fun x => D.massR (D.paperRule T) x (D.value q.k q.c))
  set Ea := D.E 0 (fun x => D.massR (D.paperRule T) x (D.value q.i q.b))
  set Eh := D.E 0 (fun x => D.massR (D.paperRule T) x (D.mark j))
  -- divide by `S`
  have key : (E1 + E2) / 4 - EC / 2 + EZ ≤ Ep + Ea - 3 * Eh := hint
  have key' := div_le_div_of_nonneg_right key hS.le
  have e : (2 * (2 * E1 / S) + 4 * E2 / S) / 16 + EZ / S - EC / (2 * S) =
      ((E1 + E2) / 4 - EC / 2 + EZ) / S := by
    field_simp
    ring
  have e2 : (Ep + Ea - 3 * Eh) / S = Ep / S + Ea / S - 3 * (Eh / S) := by
    field_simp
  rw [e]
  rw [e2] at key'
  linarith only [key', h1]

theorem hg_avg_side (b : Bool) (hh : D.Distinct) (complete : D.Coordinates) {Ω : Type} [Fintype Ω]
    (w : Ω → ℝ) (Tf : Ω → PaperTests J A) (hw : ∀ ω, 0 ≤ w ω)
    (Δ : Ω → D.DescentM) (hopp : ∀ ω j b, (Δ ω).red j b ⊆ (Tf ω).opp j b) {j : J}
    (q : D.SinglePair j)
    (hu : ∀ ω, ({D.value q.k q.c} : Finset A) ∈ (Tf ω).excl j)
    (hA : ∀ ω, ({D.value q.i q.b} : Finset A) ∈ (Tf ω).excl j)
    (hmark : D.Below (D.ht q.i) (D.mark q.k))
    (hex : ∀ ω, ∀ S ∈ (Tf ω).excl q.k, ∀ v ∈ S, D.Below (D.ht q.i) v)
    (hwit : ∀ ω, ∀ w ∈ (Tf ω).wit q.k q.c, D.Below (D.ht q.i) w)
    (hZ : D.HomBoundP w Tf q.i q.b (D.mark q.k)) :
    (2 * D.hgX w Tf q + D.hgY w Tf q) / 16 + 3/64 - D.hgCh w Tf q ≤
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
  -- the `Z` part: `HomBoundP` is `3 S ≤ 64 Σ w E[(1 − I_i) massR a]`
  have hZ' : (3:ℝ)/64 ≤ ∑ ω, w ω * (D.E 0 (fun x => (1 - miss (D.mark q.k) x) *
      D.massR (D.paperRule (Tf ω)) x (D.value q.i q.b)) / samples J) := by
    unfold HomBoundP at hZ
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

end Reservations.Selection.System
