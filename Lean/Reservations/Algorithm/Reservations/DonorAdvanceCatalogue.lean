import Reservations.DonorWordTable

/-! # §13. Dependence-specific prices for a mixed low/low edge

The four records below use the first upper slot for a distinguished
double representation. The two forms refer to 0101 and 1111 in the
basis consisting of the lower slots and their marks. The Boolean
argument records whether the first lower mark is represented.
-/
namespace Reservations.DonorTickets.Witness
set_option maxHeartbeats 12000000
set_option maxRecDepth 18000

inductive Form | d0101 | d1111 deriving DecidableEq

def Form.cap : Form → ℕ
  | .d0101 => 1536
  | .d1111 => 1664

def Form.excess : Form → ℕ
  | .d0101 => 64
  | .d1111 => 72

def upper : Form → Bool → Score.Pick
  | .d0101, false => ⟨0,Absent.g175⟩
  | .d0101, true => ⟨0,Absent.g176⟩
  | .d1111, false => ⟨0,Absent.g177⟩
  | .d1111, true => ⟨0,Absent.g178⟩

def lower : Form → Bool → Score.Pick
  | .d0101, false => ⟨0,Absent.g183⟩
  | .d0101, true => ⟨0,Absent.g184⟩
  | .d1111, false => ⟨0,Absent.g127⟩
  | .d1111, true => ⟨0,Absent.g128⟩

def full : Form → Bool → Score.Pick
  | .d0101, false => ⟨1,Absent.g69⟩
  | .d0101, true => ⟨1,Absent.g71⟩
  | .d1111, false => ⟨1,Absent.g77⟩
  | .d1111, true => ⟨1,Absent.g79⟩

def second : Form → Bool → Score.Pick
  | .d0101, false => ⟨1,Absent.g70⟩
  | .d0101, true => ⟨1,Absent.g72⟩
  | .d1111, false => ⟨1,Absent.g78⟩
  | .d1111, true => ⟨1,Absent.g80⟩

def upper' (o : Bool) : Score.Pick := ⟨2,if o then Absent.g162 else Absent.g161⟩
def lower' (o : Bool) : Score.Pick := ⟨2,if o then Absent.g150 else Absent.g149⟩

def prices : Form → Bool → Pair
  | .d0101, false => ⟨1194,2240⟩
  | .d0101, true => ⟨1306,2240⟩
  | .d1111, false => ⟨1322,2496⟩
  | .d1111, true => ⟨1434,2496⟩

def record (f : Form) (o : Bool) : Score.Record :=
  ⟨prices f o,[upper f o,lower f o,full f o,second f o,upper' o,lower' o]⟩

theorem listed (f : Form) (o : Bool) : record f o ∈ Score.actual.rows false := by
  cases f <;> cases o
  · exact List.mem_of_getElem? (i:=122) rfl
  · exact List.mem_of_getElem? (i:=78) rfl
  · exact List.mem_of_getElem? (i:=157) rfl
  exact List.mem_of_getElem? (i:=108) rfl

def peer : Form → Port
  | .d0101 => Absent.p179
  | .d1111 => Absent.p189

theorem old_price (f : Form) :
    Absent.p139.weight (peer f) = 480 ∧ (peer f).weight Absent.p139 = 480 := by
  cases f <;> decide +kernel

theorem price (f : Form) (o : Bool) :
    (upper f o).side.port.weight (peer f) = 992 ∧ (peer f).weight (upper f o).side.port = 992 := by
  cases f <;> cases o <;> decide +kernel

def covers (f : Form) (o : Bool) (p : Port) : Bool :=
  if p.role = .P ∧ p.represented = true then
    decide (1024 + f.excess ≤ p.weight (full f o).side.port ∧
      1024 + f.excess ≤ (full f o).side.port.weight p)
  else true

theorem all_pay (f : Form) (o : Bool) : (checkedColumns.ports false).all (covers f o) = true := by
  cases f <;> cases o <;> decide +kernel

theorem complete (f : Form) (o : Bool) (p : Port)
    (h : p ∈ checkedColumns.ports false) (a : p.role = .P) (b : p.represented = true) :
    1024 + f.excess ≤ p.weight (full f o).side.port ∧
      1024 + f.excess ≤ (full f o).side.port.weight p := by
  have y := List.all_eq_true.mp (all_pay f o) p h
  simpa only [covers,a,b,and_self,ite_true,decide_eq_true_eq] using y

end Reservations.DonorTickets.Witness
#print axioms Reservations.DonorTickets.Witness.complete
#print axioms Reservations.DonorTickets.Witness.price
