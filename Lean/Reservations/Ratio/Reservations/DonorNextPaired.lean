import Reservations.DonorNextPairedTag

/-! # §13. Rows and selected slots for every paired single-representation case -/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw
open Finset Parity Classical DonorTickets DonorGeometry
set_option maxHeartbeats 3000000
set_option maxRecDepth 15000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k l i : J} {b : Bool} {raw : J → ℕ}
    {p : D.SinglePair j} {q : D.SinglePair k}
    (reg : D.Regular) (hh : D.Distinct)


namespace Paired

variable {s : Style} {n : ℕ} {o : Bool} {M : J} {d : Bool}

theorem bill (a : Codes p s.data n) (cap : n ≤ s.data.capacity o) :
    Affordable p n (s.diagram o).record := by
  obtain ⟨u,v⟩ := charges s o
  have t : (n:ℝ) ≤ s.data.capacity o := by exact_mod_cast cap
  have x : (s.data.capacity o:ℝ) + 443 ≤
      (s.diagram o).record.cost.one + (s.data.source:ℝ) + s.data.designation := by exact_mod_cast u
  have y : 2 * (s.data.capacity o:ℝ) ≤
      (s.diagram o).record.cost.two + 2 * ((s.data.source:ℝ) + s.data.debit) := by exact_mod_cast v
  unfold Affordable
  rw [a.source,TwoFlows.rho,a.deb,a.name]
  constructor <;> linarith only [t,x,y]

def diagram (p : D.SinglePair j) := (style p).diagram (decide (owned p))

def sheet (p : D.SinglePair j) : SingleSheet where
  record := (diagram p).record
  upper := if low p then (diagram p).Dslot else (diagram p).P
  lower := if low p then (diagram p).P else (diagram p).Dslot
  full := (diagram p).Q

theorem main (rep : D.Represented (row p)) :
    (sheet p).upper.group = (sheet p).lower.group → multiple p := by
  by_cases has : owned p
  · exact fun _ => .inr (.inl ⟨rep,has⟩)
  have off := free_turn (style p)
  simp only [sheet,diagram,decide_eq_false has]
  split
  · exact fun e => (off e.symm).elim
  exact fun e => (off e).elim

theorem other (has : owned p) :
    (sheet p).upper.group ≠ (sheet p).full.group ∧ (sheet p).lower.group ≠ (sheet p).full.group := by
  obtain ⟨h,g⟩ := own_turn (style p)
  simp only [sheet,diagram,decide_eq_true has]
  split
  · exact ⟨g,h⟩
  exact ⟨h,g⟩

variable (rep : D.Represented (row p)) (one : ¬twice D (row p)) (pair : paired p)
include reg hh rep one pair

theorem P_port (eq : D.mark p.k + D.mark p.i = D.value M d) (vis : visible p p.i (!p.b)) :
    (diagram p).P ∈ (sheet p).record.ports ∧ Matches p p.i M (diagram p).P.side.port := by
  let info := codes reg hh rep pair 0
  refine ⟨p_mem (style p) _ (info.active (available vis)),?_⟩
  exact p_matches reg hh rep one pair info eq (tags (style p) _).1

theorem D_port (eq : D.mark p.k + D.mark p.i = D.value M d) :
    (diagram p).Dslot ∈ (sheet p).record.ports ∧ Matches p M p.i (diagram p).Dslot.side.port := by
  let info := codes reg hh rep pair 0
  exact ⟨d_mem (style p) _,d_matches reg hh rep one pair info eq (tags (style p) _).2.1⟩

theorem Q_port (has : owned p) (y : J) :
    (sheet p).full ∈ (sheet p).record.ports ∧ Matches p y y (sheet p).full.side.port := by
  let info := codes reg hh rep pair 0
  simp only [sheet,diagram,decide_eq_true has]
  exact ⟨q_mem _,q_matches reg hh rep one pair info y (tags (style p) _).2.2⟩

theorem accepts : ∃ B : RowPair D (row p), Accepts p B (sheet p) := by
  obtain ⟨M,d,e⟩ := id pair
  have upper := P_port reg hh rep one pair e
  have lower := D_port reg hh rep one pair e
  have full := Q_port reg hh rep one pair
  rcases separated hh pair reg with lo|hi
  · let B : RowPair D (row p) := ⟨M,p.i,d,!p.b,lo.trans_eq (OnePaired.low_top reg hh lo e).symm,
      (Third.eq_pair p e).trans (add_comm _ _)⟩
    have u : (sheet p).upper = (diagram p).Dslot := ite_eq_left lo
    have v : (sheet p).lower = (diagram p).P := ite_eq_left lo
    refine ⟨B,?_,?_,fun t y _ => full t y,main rep,other⟩
    · intro _
      rw [u]
      exact lower
    rw [v]
    exact upper
  let B : RowPair D (row p) := ⟨p.i,M,!p.b,d,Third.below reg hh p hi e,Third.eq_pair p e⟩
  have off : ¬low p := hi.not_gt
  have u : (sheet p).upper = (diagram p).P := ite_eq_right off
  have v : (sheet p).lower = (diagram p).Dslot := ite_eq_right off
  refine ⟨B,?_,?_,fun t y _ => full t y,main rep,other⟩
  · rw [u]
    exact upper
  intro _
  rw [v]
  exact lower

theorem valid (cap : n ≤ (style p).data.capacity (decide (owned p))) :
    Valid p n ((sheet p).plan p) := by
  have info := codes reg hh rep pair n
  obtain ⟨B,a⟩ := accepts reg hh rep one pair
  refine a.valid hh one ?_ (bill info cap)
  rw [←info.col]
  exact member _ _

end Paired

end Reservations.Selection.System.Transfer.FixedShares.PortLaw
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.Paired.valid
