import Reservations.DonorInvoice
import Reservations.IsoTodayRevise

/-!
# §13, choosing ports and pricing real unrepresented endpoints

The sign of the singleton gives the two-group assignment in the first
column. The forbidden-plane argument ensures there is at most one
neighbor in the second column. The pricing includes the actual
firstCount and does not use a P credit.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.EmptyRow
open Finset Parity Classical FixedShares DonorTickets SharedBits Isolated DonorGeometry
open Cover.CycleTree (Represents)
set_option maxHeartbeats 3100000
set_option maxRecDepth 14000
set_option linter.unusedSectionVars false
variable {I J A V : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k l i : J} {b : Bool} {raw : J → ℕ}
    {p : D.SinglePair j} {q : D.SinglePair k}
    (reg : D.Regular) (hh : D.Distinct)

def sign (D : System I J A) (j k : J) : Bool :=
  decide (∃ i, singletonRow D j k = D.value i true)

def label (I s : Bool) : Score.Pick :=
  if I then ⟨0,Present.g12⟩ else ⟨s.toNat,Absent.g12⟩

theorem assigned (I t s : Bool) : label I s ∈ (sheet I t).ports := by
  cases I <;> cases s <;> simp [label,sheet]

theorem listed_at (hp : Z j = .single p) :
    sheet (col p) (upper p) ∈ Score.actual.rows (column Z j) := by
  simp only [column,hp]
  exact listed (col p) _

include hh in
theorem sign_at (e : D.mark j = D.mark k + D.value i b) : sign D j k = b := by
  have eq : singletonRow D j k = D.value i b := cancel_left e
  cases b
  · have no : ¬∃ m, singletonRow D j k = D.value m true := by
      rintro ⟨m,v⟩
      exact Bool.false_ne_true (value_inj hh (eq.symm.trans v)).2
    simp [sign,no]
  simp [sign,show ∃ m, singletonRow D j k = D.value m true from ⟨_,eq⟩]

include reg hh in
theorem separate [Fintype I] {f : I → V × V} (hg : Represents f D.raw univ)
    (h : Adj Z j k) (g : Adj Z j l) (ne : k ≠ l) (un : ¬D.Represented (row p)) :
    (label (col p) (sign D j k)).group ≠ (label (col p) (sign D j l)).group := by
  by_cases yes : D.Represented (D.mark p.k)
  · exact (ne (empty_degree reg hh h g hg un yes)).elim
  obtain ⟨i,b,e⟩ := linked_repr h.link
  obtain ⟨t,v,u⟩ := linked_repr g.link
  obtain ⟨q,_⟩ := h.symm.is_single
  obtain ⟨r,_⟩ := g.symm.is_single
  have same := hh.inj ((complete reg hh h q un e).2.2.symm.trans (complete reg hh g r un u).2.2)
  subst t
  have diff : b ≠ v := by
    rintro rfl
    exact ne (hh.inj (add_right_cancel (e.symm.trans u)))
  rw [sign_at hh e,sign_at hh u]
  cases b <;> cases v <;> simp_all only [col,decide_false,label,Bool.false_eq_true,↓reduceIte]
  all_goals first | contradiction | decide

theorem priced (p : D.SinglePair j) (n : ℕ) (P : Port) (r s : Bool)
    (un : ¬D.Represented (row p)) (w : ℕ) (hw : Score.validWeight w) :
    residualPrice p (firstCount p n) w +
      w * (Port.credit r (label (col p) s).side.port P:ℝ) ≤
        ((sheet (col p) (upper p)).cost.atWeight w:ℝ) := by
  have zero : Port.credit r (label (col p) s).side.port P = 0 := by
    rw [Port.credit,(role (assigned (col p) (upper p) s)).1]
    rfl
  have eq : firstCount p n = count p := by rw [firstCount,ite_eq_right un]; rfl
  rw [zero,eq,Nat.cast_zero,mul_zero,add_zero]
  obtain ⟨one,two⟩ := bills p un
  unfold base at one two
  unfold Score.validWeight at hw
  rcases (show w = 1 ∨ w = 2 by omega) with rfl|rfl <;>
    norm_num [Pair.atWeight,residualPrice,TwoFlows.allowance,TwoFlows.rho] <;>
    linarith only [one,two]

/-- At a P incidence opposite an empty Q, the row has no L offset.
Only the lower bound on the P count is needed at this edge. -/
def oppositeP (P : Port) := P.role = .P ∧ P.represented = false ∧ P.cat ≠ 2 ∧ 1024 ≤ P.total

theorem compatible {P : Port} (h : oppositeP P) (I s : Bool) :
    (label I s).side.port.compatible P = true ∧
    P.compatible (label I s).side.port = true := by
  obtain ⟨r,u,c,_⟩ := h
  cases I <;> simp [label,Port.compatible,Absent.g12,Present.g12,Absent.p12,Present.p12,
    Port.PQ,r,u,c]

theorem zero_bonus (P : Port) (r I s : Bool) :
    P.credit r (label I s).side.port = 0 := by
  cases I <;> simp [Port.credit,label,Absent.g12,Present.g12,Absent.p12,Present.p12]

include reg hh in
def revised_accounts (pre : PrimaryRecords Z raw) :
    Envelopes Z (Isolated.revise Z raw) (rescue Z) :=
  accounts reg hh (revise_records reg hh pre) (fun _ _ hz hi rep => revise_paired raw hz hi rep)

end Reservations.Selection.System.Transfer.EmptyRow
#print axioms Reservations.Selection.System.Transfer.EmptyRow.priced
#print axioms Reservations.Selection.System.Transfer.EmptyRow.separate
