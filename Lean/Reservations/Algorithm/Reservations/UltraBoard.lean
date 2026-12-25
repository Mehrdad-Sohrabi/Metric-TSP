import Reservations.UltraPair

/-! ## Table correspondence for every lower-bound bucket -/
namespace Reservations.Exterior.CertKernel.Ultra
open Finset
set_option maxHeartbeats 1250000
set_option maxRecDepth 2800
set_option exponentiation.threshold 300

structure BoardOK (t : TB) (b : Board) : Prop where
  low : b.low = t.low
  tail : b.tail = t.tail
  bound : t.tail ≤ 100000000
  t000 : FiveOK t.tail t.t000 b.t000
  t001 : FiveOK t.tail t.t001 b.t001
  t010 : FiveOK t.tail t.t010 b.t010
  t011 : FiveOK t.tail t.t011 b.t011
  t100 : FiveOK t.tail t.t100 b.t100
  t101 : FiveOK t.tail t.t101 b.t101
  t110 : FiveOK t.tail t.t110 b.t110
  t111 : FiveOK t.tail t.t111 b.t111

theorem BoardOK.rep {p : P5} (hp : Proper p) {t : TB} {b : Board} (h : BoardOK t b) :
    Represents (em0 b p) (emK 0 t p) := by
  unfold em0
  rw [h.tail]
  exact ⟨covers_charge hp h.bound h.t000,covers_charge hp h.bound h.t001,
    covers_charge hp h.bound h.t010,covers_charge hp h.bound h.t011,
    covers_charge hp h.bound h.t100,covers_charge hp h.bound h.t101,
    covers_charge hp h.bound h.t110,covers_charge hp h.bound h.t111⟩

theorem board_pick {t : TB} {b : Board} {ts : List TB} {bs : List Board}
    (h : BoardOK t b) (l : List.Forall₂ BoardOK ts bs) (fl : ℕ) :
    BoardOK (pick fl t ts) (choose fl b bs) := by
  induction l generalizing t b with
  | nil => exact h
  | @cons a c ts bs ha _ ih =>
    rw [pick,choose,ha.low]
    cases Nat.ble a.low fl with
    | false => exact h
    | true => exact ih ha

def Tables (E : Endpoint) (T : Packed) : Prop :=
  BoardOK E.tab0 T.first ∧ List.Forall₂ BoardOK E.tabs T.rest

theorem Tables.rep {E : Endpoint} {T : Packed} (h : Tables E T) (r : Count.Row)
    (hr : 0 < r.total) (fl : ℕ) :
    Represents (em0 (choose fl T.first T.rest) r.bands)
      (emK 0 (pick fl E.tab0 E.tabs) r.bands) :=
  BoardOK.rep (proper r hr) (board_pick h.1 h.2 fl)

end Reservations.Exterior.CertKernel.Ultra
#print axioms Reservations.Exterior.CertKernel.Ultra.Tables.rep
