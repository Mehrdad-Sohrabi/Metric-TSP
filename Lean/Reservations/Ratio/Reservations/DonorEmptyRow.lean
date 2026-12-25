import Reservations.DonorWordTable
import Reservations.TransferTable
/-!
# Physical record prices when the residual row has no representation (§13)

The two low entries in each column have identical state costs. They
can share a single record. Incidences on the complete pair are Q, so
the vertex never claims an additional P credit.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.EmptyRow
open Parity Classical LocalBits DonorTickets
set_option maxHeartbeats 3900000
set_option maxRecDepth 16000

def sheet (I top : Bool) : Score.Record :=
  if I then
    ⟨if top then ⟨1403,1920⟩ else ⟨1629,2688⟩, [⟨0,Present.g12⟩]⟩
  else
    ⟨if top then ⟨1192,1920⟩ else ⟨1418,2688⟩, [⟨0,Absent.g12⟩,⟨1,Absent.g12⟩]⟩

theorem listed (I top : Bool) : sheet I top ∈ Score.actual.rows I := by
  cases I <;> cases top
  · exact List.mem_of_getElem? (i:=118) rfl
  · exact List.mem_of_getElem? (i:=47) rfl
  · exact List.mem_of_getElem? (i:=100) rfl
  · exact List.mem_of_getElem? (i:=52) rfl

theorem role {I top : Bool} {v : Score.Pick} (h : v ∈ (sheet I top).ports) :
    v.side.port.role = .Q ∧ v.side.port.total = 1024 ∧
      v.side.port.profile.counts.isEmpty = true := by
  cases I <;> simp only [sheet,↓reduceIte,List.mem_cons,List.not_mem_nil,or_false,
    Bool.false_eq_true] at h
  · rcases h with rfl|rfl <;> exact ⟨rfl,rfl,rfl⟩
  · subst v
    exact ⟨rfl,rfl,rfl⟩

theorem no_credit {I top : Bool} {v : Score.Pick} (h : v ∈ (sheet I top).ports)
    (q : Port) : Port.credit I v.side.port q = 0 := by
  unfold Port.credit
  rw [(role h).1]
  rfl

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J} (p : D.SinglePair j)

def col := decide (D.Represented (D.mark p.k))
def upper := decide (D.height (D.mark p.k) < D.ht p.i)
def count : ℕ :=
  if D.height (D.mark p.k) < D.ht p.i then 1024
  else if D.ht p.i < D.height (D.mark p.k) ∧ D.Represented (D.mark p.k) then 1408 else 1536

def base := (count p:ℝ) - debit p - (sourceTarget p (count p)).α - 2*(sourceTarget p (count p)).β

theorem base_eq (un : ¬D.Represented (row p)) :
    base p = if upper p then 960 else 1344 := by
  unfold base count debit sourceTarget upper
  split_ifs <;> first | contradiction | (norm_num [targets] <;> simp_all <;> omega)

theorem bills (un : ¬D.Represented (row p)) :
    base p + (443 + debit p - designation p) ≤ (sheet (col p) (upper p)).cost.one ∧
    2 * base p ≤ (sheet (col p) (upper p)).cost.two := by
  have hd : debit p = 0 := by simp only [debit,un,↓reduceIte]
  have d := (designation_range p).1
  rw [base_eq p un,hd]
  by_cases top : D.height (D.mark p.k) < D.ht p.i
  · by_cases rep : D.Represented (D.mark p.k)
    · norm_num [upper,col,sheet,rep,top]
      linarith
    · norm_num [upper,col,sheet,rep,top,designation]
  · by_cases rep : D.Represented (D.mark p.k) <;>
      norm_num [upper,col,sheet,rep,top,designation,un]

end Reservations.Selection.System.Transfer.EmptyRow
#print axioms Reservations.Selection.System.Transfer.EmptyRow.bills
