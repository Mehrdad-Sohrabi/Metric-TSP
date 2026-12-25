import Reservations.DonorNextData

/-! # §13. Choosing incidences from local slot pairs -/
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


/-- The two labelled summands, with the selected singleton first. Opposite
endpoints of adjacency are only used to detect the presence of a P label. -/
structure Entry (p : D.SinglePair j) where
  i : J
  t : J
  b : Bool
  d : Bool
  sum : row p = D.value t d + D.value i b
  seen : ∃ y, D.mark j = D.mark y + D.value i b

namespace Entry
variable (e f : Entry p)

def slot : A := D.value e.i e.b

theorem second : D.value e.t e.d = row p + e.slot := (cancel_right e.sum).symm

theorem unique (hh : D.Distinct) (h : e.slot = f.slot) : e = f := by
  obtain ⟨hi,hb⟩ := value_inj hh h
  obtain ⟨ht,hd⟩ := value_inj hh (e.second.trans ((congrArg (row p + ·) h).trans f.second.symm))
  cases e; cases f
  simp only at hi hb ht hd
  subst_vars
  rfl

theorem complete (hh : D.Distinct) (h : e.i = e.t) : D.mark e.i = row p := by
  have ub : e.d ≠ e.b := by
    intro eq
    apply row_nz p hh
    rw [e.sum,h,eq,double_zero]
  rw [e.sum,←h,bool_neP ub,add_comm,D.partner]

theorem together (hh : D.Distinct) (rep : D.Represented (row p)) (he : e.i = e.t) (hf : f.i = f.t) :
    e.slot = f.slot ∨ (row p = e.slot + f.slot ∧ multiple p) := by
  have owner := e.complete hh he
  have eq := hh.inj (owner.trans (f.complete hh hf).symm)
  by_cases same : e.b = f.b
  · left; rw [slot,slot,eq,same]
  right
  refine ⟨by rw [slot,slot,bool_neP same,eq,add_comm,D.partner,f.complete hh hf],?_⟩
  exact .inr (.inl ⟨rep,_,owner⟩)

end Entry

/-- A choice per actual local pair. -/
structure Plan (p : D.SinglePair j) where
  record : Score.Record
  atPort : Entry p → Score.Pick

structure Valid (p : D.SinglePair j) (n : ℕ) (r : Plan p) : Prop where
  listed : r.record ∈ Score.actual.rows (EmptyRow.col p)
  price : Affordable p n r.record
  used : ∀ e : Entry p, r.atPort e ∈ r.record.ports
  labels : ∀ e : Entry p, Matches p e.i e.t (r.atPort e).side.port
  groups : ∀ e f : Entry p, (r.atPort e).group = (r.atPort f).group →
    e.slot = f.slot ∨ (row p = e.slot + f.slot ∧ multiple p)

def Plan.menu (r : Plan p) : Menu (A:=A) where
  record := r.record
  pick x := if h : ∃ e : Entry p, e.slot = x then r.atPort h.choose else ⟨0,Absent.g0⟩

theorem Plan.pick (r : Plan p) (hh : D.Distinct) (e : Entry p) :
    r.menu.pick e.slot = r.atPort e := by
  have h : ∃ f : Entry p, f.slot = e.slot := ⟨e,rfl⟩
  unfold menu
  simp only [dif_pos h]
  exact congrArg _ (Entry.unique _ _ hh h.choose_spec)

theorem Valid.realizes {r : Plan p} {n : ℕ} (h : Valid p n r) (hh : D.Distinct) :
    Realizes p n r.menu := by
  refine ⟨h.listed,h.price,?_,?_⟩
  · intro i t b d s a
    let e : Entry p := ⟨i,t,b,d,s,a⟩
    rw [show r.menu.pick (D.value i b) = r.atPort e from r.pick hh e]
    exact ⟨h.used e,h.labels e⟩
  intro i t i' t' b d b' d' s u a c
  let e : Entry p := ⟨i,t,b,d,s,a⟩
  let f : Entry p := ⟨i',t',b',d',u,c⟩
  rw [show r.menu.pick (D.value i b) = r.atPort e from r.pick hh e,
      show r.menu.pick (D.value i' b') = r.atPort f from r.pick hh f]
  exact h.groups e f

end Reservations.Selection.System.Transfer.FixedShares.PortLaw
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.Valid.realizes
