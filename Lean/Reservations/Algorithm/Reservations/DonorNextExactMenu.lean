import Reservations.DonorNextExactPrice

/-! # §13. Joint high menu, primary price and complete-pair tariff -/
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


namespace HighExact
open LocalBits OneHigh UpperPanel
variable {B : RowPair D (row p)} {r : Form} (hi : high p)

open HigherOne
variable {n : ℕ} {s : Index} (rep : D.Represented (row p)) (once : ¬twice D (row p))

include hi rep once in
theorem valid_port {v : Port} {x : Index.Label} {l : Bool} {t : J}
    (a : Codes p x n)
    (tag : conforms v x.off (role p i t)
      (if t = i then true else if p.i = i then decide (D.Represented (D.mark p.i)) else false) l)
    (bit : t ≠ i → l = decide (D.ht i < D.ht t)) : Matches p i t v := by
  obtain ⟨label,f,cat,r,os,lb,_⟩ := tag
  have c := (cat_five rep).mpr hi
  exact ⟨label,f,fun _ => hi,cat.trans c.symm,by rw [r,ite_eq_right once],os.trans a.off,
    fun h => lb.trans (bit h),fun h => by omega,fun h => by omega⟩

include reg hh hi rep once in
theorem accepts (B : RowPair D (row p)) (a : Codes p s.label n) :
    Accepts p B (s.sheet (decide (owned p))) := by
  obtain ⟨u,l,f⟩ := s.tags (decide (owned p))
  have lt := OneHigh.lower B reg hh hi
  have ut : B.t ≠ B.u := fun h => B.lt.ne (congrArg D.ht h)
  have up : p.i ≠ B.u := fun h => lt.ne (congrArg D.ht h.symm)
  have low : p.i ≠ B.t := fun h => (B.lt.trans lt).ne (congrArg D.ht h.symm)
  refine ⟨fun _ => ⟨s.upper _,?_⟩,fun _ => ⟨s.lower _,?_⟩,?_,?_,?_⟩
  · apply valid_port hi rep once a (l:=false)
    · simpa [role,ut,up,low] using u
    exact fun _ => (decide_eq_false B.lt.not_gt).symm
  · apply valid_port hi rep once a (l:=true)
    · simpa [role,ut.symm,up,low] using l
    exact fun _ => (decide_eq_true B.lt).symm
  · intro own y _
    refine ⟨by rw [decide_eq_true own];exact s.complete,?_⟩
    apply valid_port hi rep once a (l:=false)
    · simpa [role] using f
    exact fun h => (h rfl).elim
  · by_cases own : owned p
    · exact fun _ => .inr (.inl ⟨rep,own⟩)
    rw [decide_eq_false own]
    exact fun eq => (s.distinct eq).elim
  intro own
  rw [decide_eq_true own]
  exact s.turn

include hh in
theorem rated (o : Bool) (info : Codes p s.label n) :
    DoubleSheet.Rate p (((s.sheet o).plan p).menu) s.label.form.charge := by
  intro i b mark vis
  let e : Entry p := ⟨i,i,b,!b,mark.trans ((D.partner i b).symm.trans (add_comm _ _)),vis⟩
  have lookup : ((s.sheet o).plan p).menu.pick (D.value i b) = (s.sheet o).full := by
    refine (((s.sheet o).plan p).pick hh e).trans ?_
    exact ite_eq_left (show e.i = e.t from rfl)
  rw [lookup,←info.col]
  exact s.pays o

def Priced (p : D.SinglePair j) (m : Menu (A:=A)) : Prop :=
  ∃ (B : RowPair D (row p)) (r : Form), r.fits B ∧ DoubleSheet.Rate p m r.charge ∧
    ∀ n ≤ r.cap (decide (owned p)), Realizes p n m

include reg hh hi rep once
theorem realize_at (rel : r.fits B) :
    ∃ m, Exact p m ∧ DoubleSheet.Rate p m r.charge ∧
      ∀ n ≤ r.cap (decide (owned p)), Realizes p n m := by
  obtain ⟨s,lab⟩ := exists_index reg hh hi rel
  have info (n : ℕ) : Codes p s.label n := lab.symm ▸ codes hi r rep once n
  have form : s.label.form = r := congrArg Index.Label.form lab
  let o := decide (owned p)
  refine ⟨((s.sheet o).plan p).menu,⟨s,o,B,by rw [form];exact rel,(info 0).col,rfl⟩,?_,?_⟩
  · rw [←form]
    exact rated hh o (info 0)
  intro n hn
  have m := s.member o
  rw [(info n).col] at m
  rw [←form] at hn
  exact ((accepts reg hh hi rep once B (info n)).valid hh once m (bill (info n) hn)).realizes hh

theorem realize (hz : Z j = .single p) (pick : Pick Z p (raw j)) :
    ∃ m, Realizes p (Paired.current Z raw p) m ∧ Exact p m ∧ Priced p m := by
  obtain ⟨u,t,a,b,lt,e⟩ := id rep
  let B : RowPair D (row p) := ⟨u,t,a,b,lt,e⟩
  obtain ⟨r,h⟩ := select reg hh hi B
  obtain ⟨m,ex,pay,cap⟩ := realize_at reg hh hi rep once h
  rw [HigherOne.unchanged hz rep hi]
  exact ⟨m,cap _ (actual_cap reg hh hi hz once h pick),ex,B,r,h,pay,cap⟩

end HighExact

end Reservations.Selection.System.Transfer.FixedShares.PortLaw
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.HighExact.realize
