import Reservations.PaperSourceOff

/-!
# The four high-count records at an unrepresented upper donor

The exceptional input is the primary count before the A and O
subtractions. All side conditions below are statements about a
binary row, its representation, a fresh coordinate, or the layout
of the lower donor. No mean or payment is assumed.

The alphabet below follows the U,C,H,F,K notation of §13.
The common witness mark is J=C+F and the residual row is R=U+C.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 2000000

inductive RecordForm
  | CHK | FHK | UHK | UJHK | HK | JHK | FH | CK
  deriving DecidableEq

def RecordForm.expr {A : Type} [Add A] (tag : RecordForm) (u c h f k : A) : A :=
  match tag with
  | .CHK => c+h+k
  | .FHK => f+h+k
  | .UHK => u+h+k
  | .UJHK => u+(c+f)+h+k
  | .HK => h+k
  | .JHK => (c+f)+h+k
  | .FH => f+h
  | .CK => c+k

def RecordForm.four (t : RecordForm) : Prop := t = .CHK ∨ t = .FHK ∨ t = .UHK ∨ t = .UJHK
def RecordForm.wide (t : RecordForm) : Prop := t.four ∨ t = .FH ∨ t = .CK

inductive TrialTest
  | any | all | full
  deriving DecidableEq

abbrev PanelState := Option (Fin 4) → F

def testMass (T : TrialTest) (u c h f k d : F) : ℕ :=
  if u+c=1 ∧ d=0 ∧ c+f=0 then
    match T with
    | .any => if h = 0 ∨ k = 0 then 1 else 0
    | .all => if h = 0 ∧ k = 0 then 1 else 0
    | .full => if u = 0 then 1 else 0
  else 0

def testAt (T : TrialTest) (w : PanelState) (d : F) :=
  testMass T (w none) (w (some 0)) (w (some 1)) (w (some 2)) (w (some 3)) d

def RecordForm.read (a : RecordForm) (w : PanelState) : F :=
  a.expr (w none) (w (some 0)) (w (some 1)) (w (some 2)) (w (some 3))

def RecordForm.qty (a : RecordForm) (T : TrialTest) : ℕ := match T with
  | .any => if a = .HK ∨ a = .JHK then 2 else 3
  | .all => if a = .HK ∨ a = .JHK then 2 else 1
  | .full => 2

theorem record_table (a : RecordForm) (T : TrialTest) :
    ∑ w : PanelState, testAt T w (a.read w) = a.qty T := by
  cases a <;> cases T <;> decide +kernel

theorem fresh_table (T : TrialTest) :
    ∑ w : Option (Option (Fin 4)) → F, testAt T (w ∘ some) (w none) =
      2 * RecordForm.CHK.qty T := by
  cases T <;> decide +kernel

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {j : J} {r : A}

namespace ResidualPair
variable (P : ResidualPair D r)

def rows := D.singleRows P.k P.t P.z P.d P.e P.f

theorem fresh (hh : D.Distinct) : D.Fresh P.rows :=
  D.single_fresh hh (P.distinct hh) P.tk P.zk P.d P.e P.f

def form (t : RecordForm) : A :=
  t.expr (D.value P.k P.d) (D.value P.t P.e) (D.mark P.t) (D.value P.z P.f) (D.mark P.z)

theorem form_read (t : RecordForm) (x : Mask A) :
    x (P.form t) = t.read (observe P.rows x) := by
  cases t <;> simp only [form,RecordForm.read,RecordForm.expr,map_add] <;> rfl

def mask (T : TrialTest) (x : Mask A) : Prop :=
  x (D.mark P.k) = 0 ∧ match T with
  | .any => x (D.mark P.t) = 0 ∨ x (D.mark P.z) = 0
  | .all => x (D.mark P.t) = 0 ∧ x (D.mark P.z) = 0
  | .full => x (D.value P.k P.d) = 0

end ResidualPair

/-- Exactly the geometric implications used for the four high records.
Both 1569+447 and 1439+447+130 are 2016. -/
def HighRecord [Fintype J] (Z : D.Family) (q : D.SinglePair j) (raw : ℕ) : Prop :=
  (raw = 2016 → ∃ (P : ResidualPair D (row q)) (t : RecordForm),
      t.four ∧ D.mark q.i = P.form t) ∧
  (raw = 1984 → D.Represented (D.mark q.i) →
      ∃ P : ResidualPair D (row q), D.Fresh (adjoin (D.mark q.i) P.rows) ∨
        D.mark q.i = P.form .HK ∨ D.mark q.i = P.form .JHK) ∧
  (raw = 1952 → D.Represented (D.mark q.i) →
      ∃ P : ResidualPair D (row q), D.mark q.i = P.form .FH ∨ D.mark q.i = P.form .CK ∨
        D.mark q.i = row q + D.mark P.k ∧ (number (Z q.i).code = 320 ∨ number (Z q.i).code = 321))

end Reservations.Selection.System.Transfer
