import Reservations.UltraBoard
import Reservations.UltraPairCheck
/-! ## Kernel comparison with the original floor tables -/
namespace Reservations.Exterior.CertKernel.Ultra
set_option maxHeartbeats 900000
set_option maxRecDepth 4000
set_option exponentiation.threshold 20000

def fiveCheck (t : ℕ) (m : T5) (x : Pairs) : Bool :=
  pairCheck t m.j0 x.u0 x.d0 && pairCheck t m.j1 x.u1 x.d1 &&
  pairCheck t m.j2 x.u2 x.d2 && pairCheck t m.j3 x.u3 x.d3 && pairCheck t m.j4 x.u4 x.d4

theorem five_sound {t : ℕ} {m : T5} {x : Pairs} (h : fiveCheck t m x = true) :
    FiveOK t m x := by
  simp only [fiveCheck,Bool.and_eq_true_iff] at h
  obtain ⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩ := h
  exact ⟨pairCheck_sound a,pairCheck_sound b,pairCheck_sound c,pairCheck_sound d,pairCheck_sound e⟩

def tableCheck (t : TB) (b : Board) : Bool :=
  ((Nat.beq b.low t.low && Nat.beq b.tail t.tail) && Nat.ble t.tail 100000000) &&
   ((fiveCheck t.tail t.t000 b.t000 && fiveCheck t.tail t.t001 b.t001) &&
    (fiveCheck t.tail t.t010 b.t010 && fiveCheck t.tail t.t011 b.t011)) &&
   ((fiveCheck t.tail t.t100 b.t100 && fiveCheck t.tail t.t101 b.t101) &&
    (fiveCheck t.tail t.t110 b.t110 && fiveCheck t.tail t.t111 b.t111))

theorem table_sound {t : TB} {b : Board} (h : tableCheck t b = true) :
    BoardOK t b := by
  simp only [tableCheck,Bool.and_eq_true_iff,Nat.beq_eq,Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨a,c⟩,d⟩,⟨⟨v,w⟩,⟨x,y⟩⟩⟩,⟨⟨z,i⟩,⟨j,k⟩⟩⟩ := h
  exact ⟨a,c,d,five_sound v,five_sound w,five_sound x,five_sound y,
    five_sound z,five_sound i,five_sound j,five_sound k⟩

def listCheck : List TB → List Board → Bool
  | [],[] => true
  | t::ts,b::bs => tableCheck t b && listCheck ts bs
  | _,_ => false

theorem list_sound {ts : List TB} {bs : List Board} (h : listCheck ts bs = true) :
    List.Forall₂ BoardOK ts bs := by
  induction ts generalizing bs with
  | nil => cases bs with
    | nil => exact .nil
    | cons => contradiction
  | cons t ts ih =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      rw [listCheck] at h
      exact .cons (table_sound (Bool.and_eq_true_iff.mp h).1) (ih (Bool.and_eq_true_iff.mp h).2)

def verify (E : Endpoint) (T : Packed) := listCheck (E.tab0::E.tabs) (T.first::T.rest)

theorem verify_sound {E : Endpoint} {T : Packed} (h : verify E T = true) : Tables E T := by
  rw [verify,listCheck] at h
  exact ⟨table_sound (Bool.and_eq_true_iff.mp h).1,list_sound (Bool.and_eq_true_iff.mp h).2⟩
end Reservations.Exterior.CertKernel.Ultra
#print axioms Reservations.Exterior.CertKernel.Ultra.verify_sound
