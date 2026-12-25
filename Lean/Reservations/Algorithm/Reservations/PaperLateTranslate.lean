import Reservations.PaperPriceMix

/-!
# A postponed translate with a witness top in §13

If the translate differs from that witness's partner, its collapse
outside the witness designation requires two fresh coins and a
further nonzero lower translate. This costs at most 1/128 in the
high-pair comparison, stronger than the needed 5/512.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity TSPGap Classical
set_option maxHeartbeats 2000000
variable {I J A : Type} [AddCommGroup A] [Module F A] (D : System I J A)
variable [Fintype J]

theorem late_own (hh : D.Distinct) (g : D.Regular) (T : PaperTests J A)
    {i t m : J} {u e : Bool} (mt : D.ht m < D.ht t) (ti : D.ht t < D.ht i)
    (low : D.Below (D.ht t) (D.mark i)) (zt : D.Top (D.ht m) (D.mark i + D.mark t))
    (np : D.mark i + D.mark t ≠ D.value m (!u))
    (V : Mask A → (J → Bool) → Prop) (hit : ∀ x s, x (D.mark m) = 0 → s m = u → V x s) :
    256 * D.E 0 (fun x => miss (D.mark i) x * ∑ s,
      ind (D.rawFail T i (D.value t e) x s ∧ ¬V x s)) ≤ 5 * samples J := by
  let ok := D.paperRule T
  let Y := D.mark i + D.mark t + D.value m (!u)
  have nz : Y ≠ 0 := fun z => np (add_right_cancel (z.trans (double_zero _).symm))
  have ylow : D.Below (D.ht m) Y := D.translate m zt (!u)
  have yt : D.Below (D.ht t) Y := fun l h => ylow l (mt.le.trans h)
  have bt : D.Top (D.ht t) (D.mark i + D.value t e) := by
    rw [add_comm]
    exact D.top_add_belowP (D.top t e) low
  have step (x s) (h : D.rawFail T i (D.value t e) x s ∧ ¬V x s) :
      x (D.mark t) = 0 ∧ x (D.mark m) = 0 ∧ s t = !e ∧ s m = !u ∧ D.FallsR ok x s Y := by
    obtain ⟨ht,hz⟩ := (D.entryR ok x s t bt).mp (D.LR_mono ok x s (D.bound i).le h.1.1)
    have te : s t = !e := by
      apply bool_neP
      intro f
      rw [f,add_assoc,double_zero,add_zero] at hz
      exact h.1.2 (D.LR_mono ok x s ti.le hz)
    rw [te,add_assoc,D.partner] at hz
    obtain ⟨hm,hy⟩ := (D.entryR ok x s m zt).mp (D.LR_mono ok x s (D.bound t).le hz)
    have mu : s m = !u := bool_neP (fun f => h.2 (hit x s hm.1 f))
    rw [mu] at hy
    exact ⟨ht.1,hm.1,te,mu,D.LR_mono ok x s (D.bound m).le hy⟩
  have avg (x) : ∑ s : J → Bool, ind (s t = !e) *
      (ind (s m = !u) * ind (D.FallsR ok x s Y)) = D.massR ok x Y / 4 := by
    rw [coin_avgP t (!e) _ (fun s => by
      simp only [D.flip_lowerR ok x s t yt,flip,(D.ht_ne mt).symm,↓reduceIte])]
    rw [coin_avgP m (!u) _ (fun s => by rw [D.flip_lowerR ok x s m ylow])]
    unfold massR
    ring
  have pt (x s) : ind (D.rawFail T i (D.value t e) x s ∧ ¬V x s) ≤
      (miss (D.mark t) x * miss (D.mark m) x) *
        (ind (s t = !e) * (ind (s m = !u) * ind (D.FallsR ok x s Y))) := by
    by_cases h : D.rawFail T i (D.value t e) x s ∧ ¬V x s
    · obtain ⟨h1,h2,h3,h4,h5⟩ := step x s h
      rw [ind_oneP h]
      simp [h1,h2,h3,h4,h5,ind,miss]
    rw [ind_zeroP h]
    exact mul_nonneg (mul_nonneg (miss_bounds _ _).1 (miss_bounds _ _).1)
      (mul_nonneg (ind_nonneg _) (mul_nonneg (ind_nonneg _) (ind_nonneg _)))
  have cost : D.E 0 (fun x => miss (D.mark i) x * ∑ s,
      ind (D.rawFail T i (D.value t e) x s ∧ ¬V x s)) ≤
      D.E 0 (fun x => (samples J / 8) * (miss (D.mark i) x * miss (D.mark t) x *
        miss (D.mark m) x)) := by
    apply D.ev_mono 0 (fun _ => fair)
    intro x
    have h := sum_le_sum fun s (_ : s ∈ (univ : Finset (J → Bool))) => pt x s
    rw [←mul_sum,avg] at h
    have nzm := mul_nonneg (miss_bounds (D.mark t) x).1 (miss_bounds (D.mark m) x).1
    have saved := mul_le_mul_of_nonneg_left (D.mass_halfP ok g.complete x nz) nzm
    have h' := mul_le_mul_of_nonneg_left h (miss_bounds (D.mark i) x).1
    linarith only [h',mul_le_mul_of_nonneg_left saved (miss_bounds (D.mark i) x).1]
  have nm : D.mark m ≠ D.mark i + D.mark t := by
    intro f
    have h := zt.2
    rw [←f,D.mark_lower m _ le_rfl] at h
    exact zero_ne_one h
  rw [D.E_mul,D.fair_three hh g.complete (D.ht_ne ti) (D.ht_ne (mt.trans ti))
    (D.ht_ne mt) nm] at cost
  linarith only [cost,samples_pos (J:=J)]

end Reservations.Selection.System
