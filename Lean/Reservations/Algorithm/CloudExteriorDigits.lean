import CloudExteriorMatrix

/-! Weighted counts by base expansion. The sum of ordinary tree weights
plus one exceeds every coefficient, including when there is no tree.
A second tree count with each edge weighted by a power of that base
therefore encodes the exact histogram of the additive statistic. -/
namespace Reservations.Exterior.Code
open Finset Trees
open MetricTSP (edgePairs)
set_option maxHeartbeats 1200000

theorem digit_eq {α : Type} [Fintype α] (w r : α → ℕ) (b : ℕ) (hb : (∑ i,w i) < b) (j : ℕ) :
    ((∑ i, w i * b ^ r i) / b^j) % b = ∑ i, if r i = j then w i else 0 := by
  have pos : 0 < b := (Nat.zero_le _).trans_lt hb
  let low := ∑ i, if r i < j then w i * b ^ r i else 0
  let high := ∑ i, if j < r i then w i * b ^ (r i - j - 1) else 0
  let hit := ∑ i, if r i = j then w i else 0
  have small : low < b^j := by
    cases j with
    | zero => simp [low]
    | succ j =>
      calc
        low ≤ ∑ i, w i * b^j := by
          refine sum_le_sum fun i _ => ?_
          split
          · rename_i h
            exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (Nat.le_of_lt_succ h))
          exact Nat.zero_le _
        _ = (∑ i,w i)*b^j := (sum_mul ..).symm
        _ < b^(j+1) := by
          rw [pow_succ']
          exact Nat.mul_lt_mul_of_pos_right hb (by positivity)
  have fits : hit < b := by
    apply lt_of_le_of_lt _ hb
    refine sum_le_sum fun i _ => ?_
    split <;> omega
  have eq : (∑ i, w i * b ^ r i) = low + b^j * (hit + b * high) := by
    unfold low hit high
    rw [mul_sum,←sum_add_distrib,mul_sum,←sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rcases lt_trichotomy (r i) j with h|h|h
    · simp [h,h.ne,h.not_gt]
    · simp [h,Nat.mul_comm]
    · simp only [ite_eq_right h.not_gt,ite_eq_right h.ne',ite_eq_left h,zero_add]
      conv_lhs => rw [show r i = j + (1 + (r i - j - 1)) by omega,pow_add,pow_add,pow_one]
      ring
  rw [eq,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt small,zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt fits]

def total (counter : Counter) (n : ℕ) (w : Pair → ℕ) :=
  (counter (n,(edgePairs n).map w)).toNat

def histogram (counter : Counter) (n : ℕ) (w r : Pair → ℕ) (j : ℕ) :=
  let b := total counter n w + 1
  total counter n (fun e => w e * b ^ r e) / b ^ j % b

def raw {n : ℕ} (w : Pair → ℕ) (T : Sample n) := ∏ e ∈ T.val, w (code e)
def stat {n : ℕ} (r : Pair → ℕ) (T : Sample n) := ∑ e ∈ T.val, r (code e)

theorem total_eq {counter : Counter} (spec : Counts counter) (n : ℕ) (w : Pair → ℕ) :
    total counter n w = ∑ T : Sample n, raw w T := by
  have eq : counter (n,(edgePairs n).map w) = (↑(∑ T : Sample n, raw w T) : ℤ) := by
    apply Int.cast_injective (α:=ℚ)
    rw [spec]
    unfold raw
    push_cast
    rfl
  rw [total,eq,Int.toNat_natCast]

theorem histogram_eq {counter : Counter} (spec : Counts counter) (n : ℕ) (w r : Pair → ℕ)
    (j : ℕ) : histogram counter n w r j = ∑ T : Sample n, if stat r T = j then raw w T else 0 := by
  let b := total counter n w + 1
  have fits : (∑ T : Sample n, raw w T) < b := by rw [←total_eq spec]; exact Nat.lt_succ_self _
  have term (T : Sample n) :
      raw (fun e => w e * b ^ r e) T = raw w T * b ^ stat r T := by
    unfold raw stat
    rw [prod_mul_distrib,prod_pow_eq_pow_sum]
  change total counter n (fun e => w e * b ^ r e) / b ^ j % b = _
  rw [total_eq spec]
  simp_rw [term]
  exact digit_eq _ _ b fits j

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.histogram_eq
