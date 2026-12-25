import Reservations.PaperAntiPrice

/-!
# The partner-translate charge in §13

Under three homogeneous mask equations the translated witness
designation and the test designation cost one quarter. The second
witness and the inactive lower-owner term save enough to price the
test at 5/512 in the gain.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity TSPGap Classical
set_option maxHeartbeats 2000000
variable {I J A : Type} [AddCommGroup A] [Module F A] (D : System I J A)

def blockingPair (t m : J) (e u : Bool) (x : Mask A) (s : J → Bool) : Prop :=
  (x (D.mark t) = 0 ∧ s t = !e) ∧ (x (D.mark m) = 0 ∧ s m = !u)

variable [Fintype J]

theorem block_avg {t m a : J} (tm : t ≠ m) (ta : t ≠ a) (ma : m ≠ a)
    (e u v : Bool) (x : Mask A) :
    ∑ s, ind (D.blockingPair t m e u x s ∧ ¬D.designPair m a u v x s) =
      miss (D.mark t) x * miss (D.mark m) x * (samples J/4 - samples J/8 * miss (D.mark a) x) := by
  let K := fun s : J → Bool => 1 - miss (D.mark a) x * ind (s a = v)
  have pt (s) : ind (D.blockingPair t m e u x s ∧ ¬D.designPair m a u v x s) =
      miss (D.mark t) x * miss (D.mark m) x *
        (ind (s t = !e) * (ind (s m = !u) * K s)) := by
    by_cases ht : x (D.mark t) = 0 ∧ s t = !e
    · by_cases hm : x (D.mark m) = 0 ∧ s m = !u
      ·
        by_cases ha : x (D.mark a) = 0 <;> by_cases hs : s a = v <;>
          simp [blockingPair,designPair,ht,hm,K,ha,hs,ind,miss]
      rcases not_and_or.mp hm with hm|hm <;> simp [blockingPair,hm,ind,miss]
    rcases not_and_or.mp ht with ht|ht <;> simp [blockingPair,ht,ind,miss]
  rw [sum_congr rfl (fun s _ => pt s),←mul_sum,
    coin_avgP t (!e) _ (fun s => by simp only [K,flip,ta.symm,tm.symm,↓reduceIte]),
    coin_avgP m (!u) _ (fun s => by simp only [K,flip,ma.symm,↓reduceIte])]
  unfold K
  rw [sum_sub_distrib,sum_oneP,←mul_sum,coin_halfP]
  ring

theorem block_charge (hh : D.Distinct) (g : D.Regular)
    {i k t m a : J} (mt : D.ht m < D.ht t) (at' : D.ht a < D.ht t) (ma : m ≠ a)
    (ti : D.ht t < D.ht i) (e u v : Bool) (z : D.mark i + D.mark t = D.value m (!u)) :
    D.E 0 (fun x => miss (D.mark i) x *
      ∑ s, (2 - miss (D.mark k) x) *
        ind (D.blockingPair t m e u x s ∧ ¬D.designPair m a u v x s)) ≤ 5 * samples J / 128 := by
  let Q := fun x => miss (D.mark i) x * miss (D.mark t) x * miss (D.mark m) x
  have hx : D.mark m ≠ D.mark i + D.mark t := by rw [z]; exact hh.sep _ _ _
  have mean : D.E 0 Q = 1/8 := D.fair_three hh g.complete (D.ht_ne ti)
    (D.ht_ne (mt.trans ti)) (D.ht_ne mt) hx
  have bound (x) : miss (D.mark i) x * ∑ s, (2 - miss (D.mark k) x) *
        ind (D.blockingPair t m e u x s ∧ ¬D.designPair m a u v x s) ≤
      samples J/2 * Q x - samples J/4 * (Q x * miss (D.mark a) x) -
        samples J/8 * (Q x * miss (D.mark k) x) := by
    rw [←mul_sum,D.block_avg (D.ht_ne mt) (D.ht_ne at') ma]
    have q0 : 0 ≤ Q x :=
      mul_nonneg (mul_nonneg (miss_bounds _ _).1 (miss_bounds _ _).1) (miss_bounds _ _).1
    have h := mul_nonneg (mul_nonneg (samples_pos (J:=J)).le q0)
      (mul_nonneg (miss_bounds (D.mark k) x).1 (sub_nonneg.mpr (miss_bounds (D.mark a) x).2))
    unfold Q at h ⊢
    linarith only [h]
  have h := D.ev_mono 0 (fun _ => fair) D.n bound
  change D.E 0 _ ≤ D.E 0 _ at h
  rw [D.E_sub,D.E_sub,D.E_mul,D.E_mul,D.E_mul,mean] at h
  have aux (l : J) : 1/8/2 ≤ D.E 0 (fun x => Q x * miss (D.mark l) x) := by
    rw [← mean]
    exact D.E_halving_three g.complete (D.mark_below i) (D.mark_below t) (D.mark_below m)
      (D.mark_below l)
  have hp := samples_pos (J:=J)
  linarith only [h,mul_le_mul_of_nonneg_left (aux k) hp.le,mul_le_mul_of_nonneg_left (aux a) hp.le]

end Reservations.Selection.System
