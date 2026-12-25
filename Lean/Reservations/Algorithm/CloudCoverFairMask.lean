import CloudCoverFairDice
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Encoding of a sample world as a mask and designation vector.
The finite-pivot recursion here is exactly the one used to define
the donor expectation in Reservations.Means. -/
noncomputable section
namespace Reservations.Paper.Fair
open Finset Selection Selection.System Parity
open scoped Classical
set_option maxHeartbeats 1550000
set_option maxRecDepth 8400

variable {I J A : Type} [AddCommGroup A] [Module F A] (D : System I J A)

def pivot (b : Fin D.n → Bool) : ℕ → Mask A
  | 0 => 0
  | k+1 => if h : k < D.n then
      if b ⟨k,h⟩ then pivot b k + D.test k else pivot b k
    else pivot b k

theorem pivot_flip (b : Fin D.n → Bool) (i : Fin D.n) (k : ℕ) (h : k ≤ i.val) :
    pivot D (Selection.flip i b) k = pivot D b k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hl : k < D.n := Nat.lt_of_lt_of_le h i.isLt.le
    have neq : (⟨k,hl⟩ : Fin D.n) ≠ i := fun e =>
      (Nat.ne_of_lt h) (congrArg Fin.val e)
    rw [pivot,pivot,dif_pos hl,dif_pos hl,ih (by omega)]
    simp only [Selection.flip,neq,if_false]

theorem pivot_change (b : Fin D.n → Bool) (k : ℕ) (h : k < D.n) (f : Mask A → ℝ) :
    D.change 0 k f (pivot D b k) =
      (f (pivot D b (k+1))+f (pivot D (Selection.flip ⟨k,h⟩ b) (k+1)))/2 := by
  have eq : D.prob 0 k (pivot D b k) = 1/2 := by
    unfold prob
    cases D.owner k <;> simp
  rw [change,eq,pivot,pivot,dif_pos h,dif_pos h,
    pivot_flip D b ⟨k,h⟩ k le_rfl]
  simp only [Selection.flip,if_pos rfl]
  cases b ⟨k,h⟩ <;> simp <;> ring

theorem uniform_pair {K : Type} [Fintype K] (i : K) (f : (K → Bool) → ℝ) :
    uniform (fun b => (f b + f (Selection.flip i b))/2) = uniform f := by
  have he := (flipEquiv i).sum_comp f
  change (∑ b, f (Selection.flip i b)) = ∑ b, f b at he
  unfold uniform
  rw [← sum_div,sum_add_distrib,he]
  ring

theorem pivot_mean (k : ℕ) (hk : k ≤ D.n) (f : Mask A → ℝ) :
    D.ev 0 k f = uniform (fun b => f (pivot D b k)) := by
  induction k generalizing f with
  | zero => exact (uniform_const (K:=Fin D.n) (f 0)).symm
  | succ k ih =>
    rw [ev,ih (by omega)]
    simp only [pivot_change D _ k hk]
    exact uniform_pair (⟨k,hk⟩ : Fin D.n) (fun b => f (pivot D b (k+1)))

variable {m : ℕ}

def mask (W : Bits) := pivot D (fun i => W.contains i.val) D.n

def orientation (n : ℕ) (e : J ≃ Fin m) (W : Bits) (j : J) := W.contains (n+(e j).val)

def decode (e : J ≃ Fin m) (f : Draw J A) (W : Bits) :=
  f (mask D W) (orientation D.n e W)

theorem decode_pack (e : J ≃ Fin m) (f : Draw J A) (b : Fin D.n → Bool) (s : J → Bool) :
    decode D e f (pack e b s) = f (pivot D b D.n) s := by
  have left : (fun i : Fin D.n => (pack e b s).contains i.val) = b := funext (pack_pivot e b s)
  have right : orientation D.n e (pack e b s) = s := funext (pack_coin e b s)
  rw [decode,mask,left,right]

variable [Fintype J]

theorem mean_full (e : J ≃ Fin m) (f : Draw J A) :
    D.mean f = both D.n e (decode D e f) := by
  rw [mean,E,pivot_mean D _ le_rfl]
  simp only [both,decode_pack,uniform]

theorem local_mean (e : J ≃ Fin m) (f : Draw J A) {k : ℕ} {L : Rows}
    (hf : Local (D.n+m) L k (decode D e f)) :
    D.mean f = average (sample (D.n+m) L k) (decode D e f) :=
  (mean_full D e f).trans (((both_symmetric D.n e).law L k).exact hf)

end Reservations.Paper.Fair
#print axioms Reservations.Paper.Fair.local_mean
