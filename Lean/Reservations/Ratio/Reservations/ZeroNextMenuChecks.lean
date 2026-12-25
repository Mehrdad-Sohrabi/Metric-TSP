import Reservations.ZeroNextMenuCatalog
/-! # §13. Membership, prices, turns and role fields of the single lower records -/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw.LowerOne.Index
open DonorTickets
set_option maxHeartbeats 26000000
set_option maxRecDepth 23000

def Label.off (x : Label) := if x.flag then (130 : ℕ) else 0
def Label.deb (x : Label) := if x.flag then (112 : ℕ) else 0
def Label.designation (x : Label) := if x.col then (202 : ℕ) else 369
def Label.source (x : Label) := if x.flag then (if x.col then (256 : ℕ) else 288) else 416

def right (x : Label) (v : Port) (r : Role) (m b : Bool) : Prop :=
  v.role = r ∧ v.represented = m ∧ v.highDouble = false ∧ v.cat = 0 ∧ v.reps = 1 ∧
  v.offset = x.off ∧ v.lower = b ∧ v.coincidence = x.form.coin

theorem tags (r : Index) (o : Bool) :
    let x := r.label
    let s := r.sheet o
    right x s.upper.side.port .R false false ∧ right x s.lower.side.port .R false true ∧
      right x s.full.side.port .Q true false := by
  cases r <;> cases o <;> exact ⟨by repeat' constructor,by repeat' constructor,by repeat' constructor⟩

theorem ports (r : Index) (o : Bool) :
    (r.sheet o).upper ∈ (r.sheet o).record.ports ∧
    (r.sheet o).lower ∈ (r.sheet o).record.ports := by
  cases r <;> cases o <;> exact ⟨List.mem_of_getElem? (i:=0) rfl,List.mem_of_getElem? (i:=1) rfl⟩

theorem complete (r : Index) :
    (r.sheet true).full ∈ (r.sheet true).record.ports := by
  cases r <;> exact List.mem_of_getElem? (i:=2) rfl

theorem turns (r : Index) :
    (r.sheet false).upper.group ≠ (r.sheet false).lower.group ∧
    (r.sheet true).upper.group ≠ (r.sheet true).full.group ∧
    (r.sheet true).lower.group ≠ (r.sheet true).full.group := by
  cases r <;> decide +kernel

theorem charges (r : Index) (o : Bool) :
    let c := r.label
    let t := (r.sheet o).record.cost
    c.form.cap o + 443 ≤ t.one + c.source + c.designation ∧
    2 * c.form.cap o ≤ t.two + 2*(c.source + c.deb) := by
  cases r <;> cases o <;> decide +kernel

end Reservations.Selection.System.Transfer.FixedShares.PortLaw.LowerOne.Index
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.LowerOne.Index.tags
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.LowerOne.Index.charges
