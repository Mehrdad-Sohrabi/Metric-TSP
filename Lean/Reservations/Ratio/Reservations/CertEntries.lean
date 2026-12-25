import Reservations.CertMeans
import Reservations.CertCoordinates

/-!
# Weighted charge bounds in each table used by the checker

The first Boolean indexes failure of the first distinguished trial.
The other two Booleans index success, in order. The statement below
holds entry by entry at the selected floor.
-/
namespace Reservations.Exterior.CertKernel
open Finset
set_option maxHeartbeats 1200000

def TB.bits (T : TB) : Bool → Bool → Bool → T5
  | false, false, false => T.t000
  | false, false, true  => T.t001
  | false, true, false  => T.t010
  | false, true, true   => T.t011
  | true, false, false  => T.t100
  | true, false, true   => T.t101
  | true, true, false   => T.t110
  | true, true, true    => T.t111

def EM.bits (T : EM) : Bool → Bool → Bool → M
  | false, false, false => T.e000
  | false, false, true  => T.e001
  | false, true, false  => T.e010
  | false, true, true   => T.e011
  | true, false, false  => T.e100
  | true, false, true   => T.e101
  | true, true, false   => T.e110
  | true, true, true    => T.e111

theorem emK_bits (T : TB) (p : P5) (i j k : Bool) {s : ℕ} (hs : s ≤ 3) :
    (emK s T p).bits i j k = (T.bits i j k).mean T.tail p s := by
  interval_cases s <;> cases i <;> cases j <;> cases k <;> rfl

theorem entry_eq (B : IntBox) (a b : Fin 8) (i j k : Bool) :
    B.entry a b i j k = (getN (B.e.bits i j k) a b:ℝ) := by
  cases i <;> cases j <;> cases k <;> rfl

noncomputable def TB.weighted (T : TB) (f : ℕ → ℝ) (s : ℕ) (a b : Fin 8) (i j k : Bool) :=
  ((T.tail:ℝ) + ∑ u ∈ range (5-s), (((T.bits i j k).shifted a b s u:ℝ)-T.tail)*f u)/10^8

theorem table_bound (E : Endpoint) (V A l h d t : ℕ) {p : P5} {f : ℕ → ℝ}
    (hp : p.Bounds f) {s : ℕ} (hs : s ≤ 3) (a b : Fin 8) (i j k : Bool) :
    (chargedTable E V l t).weighted f s a b i j k ≤
      (leafBox E s V A p l h d t).entry a b i j k / 10^8 := by
  rw [entry_eq]
  let T := chargedTable E V l t
  change T.weighted f s a b i j k ≤ (getN ((emK s T p).bits i j k) a b:ℝ) / 10^8
  rw [emK_bits T p i j k hs]
  exact div_le_div_of_nonneg_right (mean_bound T.tail hp (T.bits i j k) a b hs) (by positivity)

end Reservations.Exterior.CertKernel
