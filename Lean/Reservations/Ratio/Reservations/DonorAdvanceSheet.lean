import Reservations.DonorAdvanceWitness
import Reservations.QDoubleBook

/-! # §13. Realize the selected dependent double records

A witness specifies the order of both residual representations, so
the distinguished incidence is the first upper slot. All positions
use the same record. Its Q charge is paid at the new rate without
taking any part of the ordinary-edge rebate.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw.Adaptive
open Finset Parity Classical DonorTickets DonorGeometry SharedBits PartnerCharge
open DoubleSheet
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k i : J} {b : Bool} {raw : J → ℕ}
    {p : D.SinglePair j} {q : D.SinglePair k} {f : Witness.Form}
    {B : ResidualPair D (row p)} {M : J → Menu (A:=A)}
    (reg : D.Regular) (hh : D.Distinct)

def sheet (f : Witness.Form) (o : Bool) : DoubleSheet :=
  ⟨Witness.record f o,Witness.upper f o,Witness.lower f o,
    Witness.upper' o,Witness.lower' o,Witness.full f o⟩

theorem positions (f : Witness.Form) (o : Bool) : (sheet f o).Positions := by
  cases f <;> cases o <;> constructor <;>
    first | exact ⟨List.mem_of_getElem? (i:=0) rfl,List.mem_of_getElem? (i:=1) rfl⟩ |
      exact ⟨List.mem_of_getElem? (i:=4) rfl,List.mem_of_getElem? (i:=5) rfl⟩ |
      exact List.mem_of_getElem? (i:=2) rfl | exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem tags (f : Witness.Form) (o : Bool) :
    let r := sheet f o
    let off := if o then 130 else 0
    conforms r.upper.side.port 0 off .R false false ∧
    conforms r.lower.side.port 0 off .R false true ∧
    conforms r.upper'.side.port 0 off .R false false ∧
    conforms r.lower'.side.port 0 off .R false true ∧
    conforms r.full.side.port 0 off .Q true false := by
  cases f <;> cases o <;> repeat' constructor

def own (p : D.SinglePair j) := decide (D.Represented (D.mark p.i))

def menu (B : ResidualPair D (row p)) (f : Witness.Form) : Menu (A:=A) :=
  ((sheet f (own p)).plan B).menu

variable (good : Boost p)
include reg hh good

theorem col : EmptyRow.col p = false :=
  decide_eq_false (upper_absent reg hh good.1 good.2.1)

theorem labels : Labels p B (sheet f (own p)) := by
  have tw := good.2.1
  have cat := ((cat_zero tw.repr).mpr good.1).symm
  have off : (if own p then 130 else 0) = offset p := by
    have h : D.ht p.i < D.height (D.mark p.k) := good.1
    have off : ¬high p := h.ne'
    simp [offset,own,h.le,off]
  have lt := low_side reg hh B good.1
  have top := first_distinct reg hh B tw
  have left := (LowerPanel.fstLow B lt good.2.2).distinct hh
  have right := (LowerPanel.sndLow B lt good.2.2).distinct hh
  have t : B.t ≠ B.k := fun e => B.tk.ne (congrArg D.ht e)
  have z : B.z ≠ B.k := fun e => B.zk.ne (congrArg D.ht e)
  obtain ⟨u,v,u',v',w⟩ := tags f (own p)
  exact ⟨ordinary_match reg hh tw cat off u top left.symm t (decide_eq_false B.tk.not_gt).symm,
    ordinary_match reg hh tw cat off v left.symm top t.symm (decide_eq_true B.tk).symm,
    ordinary_match reg hh tw cat off u' top right.symm z (decide_eq_false B.zk.not_gt).symm,
    ordinary_match reg hh tw cat off v' right.symm top z.symm (decide_eq_true B.zk).symm,
    complete_match reg hh tw cat off w⟩

theorem affordable (f : Witness.Form) :
    Affordable p f.cap (sheet f (own p)).record := by
  obtain ⟨lo,tw,no⟩ := good
  have un := upper_absent reg hh lo tw
  have lt : D.ht p.i < D.height (D.mark p.k) := lo
  have z := (cat_zero tw.repr).mpr lo
  change Affordable p f.cap (Witness.record f (own p))
  cases f <;> by_cases yes : D.Represented (D.mark p.i) <;>
    norm_num [Affordable,Witness.record,Witness.prices,Witness.Form.cap,own,
      base,z,TwoFlows.rho,designation,debit,lt,lt.not_gt,yes,un,tw.repr,sourceTarget,
      tw,targets,no]

theorem realizes : Realizes p f.cap (menu B f) := by
  have m := Witness.listed f (own p)
  rw [←col reg hh good] at m
  exact (valid hh good.2.1 (positions f (own p)) (labels reg hh good) m
    (affordable reg hh good f)).realizes hh

theorem rate : DoubleSheet.Rate p (menu B f) (1024 + f.excess) := by
  intro i b owner see
  rw [menu,q_lookup hh B _ owner see,col reg hh good]
  exact Witness.complete f (own p)

variable (rel : LowerPanel.Related B f)

include rel
theorem primary_bound (hp : Z j = .single p) (off : ¬D.pairedChild j) :
    primaryCount Z j ≤ (f.cap : ℝ) :=
  (remaining_upper reg hh p hp off good.2.1.repr).trans
    (LowerPanel.related_cap B reg hh (low_side reg hh B good.1) good.2.2 hp rel)

theorem complete {n : J → ℕ} (v : LocalMenus Z n M) (a : Adj Z j k)
    (e : D.mark j = D.mark k + D.value i b)
    (hp : Z j = .single p) (hq : Z k = .single q) (rq : D.Represented (row q))
    (t : q.i = i) (m : M j = menu B f) :
    priced Z M j k i b ∧ priced Z M k j i b := by
  have E := edge reg hh a p q e
  have y := E.flip.owner hh t
  rw [t] at y
  obtain ⟨mem,r,flag⟩ := v.partner reg hh a e hp hq good.2.1.repr rq t
  have paid : DoubleSheet.Rate p (M j) (1024 + f.excess) := m.symm ▸ rate reg hh good
  obtain ⟨u,w⟩ := paid y ⟨k,e⟩ _ mem r flag
  have x := LowerPanel.related_excess B reg hh (low_side reg hh B good.1) good.2.2 hp rel
    a hq t e good.1
  have z := (QSingle.charge_split reg hh a e p).trans (add_le_add (le_refl _) x)
  unfold priced quote
  exact ⟨z.trans (by exact_mod_cast w),flip_price.trans (z.trans (by exact_mod_cast u))⟩

end Reservations.Selection.System.Transfer.FixedShares.PortLaw.Adaptive
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.Adaptive.complete
