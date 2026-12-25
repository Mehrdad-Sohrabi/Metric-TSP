import Reservations.DonorAdvanceTariff
import Reservations.DonorAdvanceSelection

/-! # §13. Select the primary count and the ordinary record from one common layout

At an unpaired low double the primary reservation is precisely the
count in its layout. This keeps the 1760 exception in the source
bound synchronized with the exceptional double catalogue record.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw.Adaptive.Model
open Finset Parity Classical DonorTickets DonorGeometry SharedBits PartnerCharge
open LowerPanel Isolated
set_option maxHeartbeats 4500000
set_option maxRecDepth 16000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k i : J} {b : Bool} {raw : J → ℕ}
    {p : D.SinglePair j} {q : D.SinglePair k} {l : Layout}
    {B : ResidualPair D (row p)} {M : J → Menu (A:=A)}
    (reg : D.Regular) (hh : D.Distinct)

structure Entry (Z : D.Family) (j : J) where
  p : D.SinglePair j
  hp : Z j = .single p
  good : Boost p
  B : ResidualPair D (row p)
  l : Layout
  fit : LowerPanel.Fits B l

def hasEntry (Z : D.Family) (j : J) := Nonempty (Entry Z j)
def entry (h : hasEntry Z j) : Entry Z j := Classical.choice h
def matched (Z : D.Family) (raw : J → ℕ) := ∀ j (h : hasEntry Z j), raw j = (entry h).l.style.cap

def select (Z : D.Family) (M : J → Menu (A:=A)) (j : J) : Menu (A:=A) :=
  if h : hasEntry Z j then menu (entry h).B (entry h).l else M j

def count (Z : D.Family) (raw : J → ℕ) (j : J) :=
  if hasEntry Z j then raw j else RSingle.raised Z raw j

theorem absent (hp : Z j = .single p) (h : ¬ Boost p) : ¬hasEntry Z j := by
  rintro ⟨⟨p',hp',g,_⟩⟩
  obtain rfl := Profile.single.inj (hp.symm.trans hp')
  exact h g

theorem present_data (hp : Z j = .single p) (h : hasEntry Z j) :
    ∃ (B : ResidualPair D (row p)) (l : Layout), Boost p ∧ LowerPanel.Fits B l ∧
      select Z M j = menu B l ∧ (entry h).l = l := by
  rw [select,dite_eq_left h]
  obtain ⟨p',hp',g,B,l,f⟩ := entry h
  obtain rfl := Profile.single.inj (hp.symm.trans hp')
  exact ⟨B,l,g,f,rfl,rfl⟩

theorem revised (h : hasEntry Z j) :
    Isolated.revise Z (count Z raw) j = raw j := by
  rw [Isolated.revise_off _ (entry h).hp (fun u => (entry h).good.1.asymm u.1)]
  exact ite_eq_left h

include reg hh
theorem present (hp : Z j = .single p) (g : Boost p) : hasEntry Z j := by
  obtain ⟨B⟩ := g.2.1.pair
  obtain ⟨l,f⟩ := layouts B hh (DoubleSheet.low_side reg hh B g.1) g.2.2
  exact ⟨⟨p,hp,g,B,l,f⟩⟩

theorem tally (hp : Z j = .single p) (g : Boost p) (fit : LowerPanel.Fits B l) :
    LowTally Z p l.style.cap := by
  have lt := DoubleSheet.low_side reg hh B g.1
  constructor
  · rw [←l.main_count]
    cases l
    · exact bound_both B reg hh lt g.2.2 hp fit
    · rename_i m
      obtain ⟨fr,e⟩ := fit
      exact bound_marked B reg hh lt g.2.2 hp m e fr
    rename_i a b
    obtain ⟨fr,e⟩ := fit
    exact bound_one B reg hh lt g.2.2 hp a b e fr
  · cases l.style <;> decide
  · cases l.style <;> decide
  intro h
  have eq : l = .one .hk false := by
    cases l with
    | independent => exact absurd h (by decide)
    | marked m => cases m <;> exact absurd h (by decide)
    | one a b => cases a <;> cases b <;> first | rfl | exact absurd h (by decide)
  subst l
  obtain ⟨fr,e⟩ := fit
  exact ⟨B,e,lower_fresh B lt fr⟩

end Reservations.Selection.System.Transfer.FixedShares.PortLaw.Adaptive.Model
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.Adaptive.Model.tally
