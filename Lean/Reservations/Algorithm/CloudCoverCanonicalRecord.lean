import CloudCoverCanonicalRenamed
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The proof may assume the exact orientation and owner choices
specified by the displayed group identifiers. -/
noncomputable section
namespace Reservations.Paper.DirectedLP.PhysicalData
open Finset TSPGap Cover Cover.CycleTree Purchase Paths.Graphic
open scoped Classical
set_option maxHeartbeats 1750000
set_option maxRecDepth 9200

variable {n m : ℕ} {K : Type} [Fintype K] {G : Groups n (Fin m) K}
    {u : Grouped} {c : Vec n} {budget : ℝ}

abbrev Base (G : Groups n (Fin m) K) (hn : 0 < n) := standard G ⟨0,hn⟩

structure Record (G : Groups n (Fin m) K) (u : Grouped) extends Displayed G u where
  hn : 0 < n
  span : Spans G Set.univ
  off : G.Loopless
  del : (Base G hn).basis.Deletable
  f : Physical.Sides (n:=n) (I:=Fin m)
  cut : (Base G hn).Elementary f
  canonical : ∀ j : Owners (Base G hn).basis f, ∀ i, groupSum (Base G hn).basis f i = j.val →
    d (owner (Base G hn).basis f j,false) ≤ d (i,false)

inductive Arranged (c : Vec n) (budget : ℝ) (u : Grouped) : Prop
  | actual {m : ℕ} {K : Type} [Fintype K] {G : Groups n (Fin m) K}
    (P : Record G u) (hm : G.Cheapest c) (hmin : G.minimum c ≤ mu)
    (paid : p*G.physical c + (2-3*p)*G.minimum c ≤ budget)

theorem arranged {least : Fin m → Edge n} (h : SignedGroups c least budget u) :
    Arranged c budget u := by
  cases ready h with
  | @actual m K _ H hn d hl hs hm hmin del f cut paid =>
    let π := arrange H ⟨0,hn⟩ f (fun i => d.d (i,false))
    have hw : ∀ i x y, Relation.ReflTransGen (Open H i) x y :=
      reaches (Base H hn) del (fun _ => false)
    let P : Record (relabel H π) u := {
      toDisplayed := rename π d
      hn := hn
      span := relabel_spans π hs
      off := relabel_loopless π hl
      del := standard_connected _ (relabel_open π hw)
      f := renameCut π f
      cut := cut_renamed π cut
      canonical := lowest H ⟨0,hn⟩ f (fun i => d.d (i,false)) }
    refine .actual P (fun i => hm (π i)) ?_ ?_
    · rw [relabel_minimum]; exact hmin
    rw [relabel_minimum,relabel_physical]
    exact paid

def auxBox : Aux K ≃ K where
  toFun e := e.val.get (Option.isSome_iff_ne_none.mpr e.property)
  invFun k := ⟨some k,by simp⟩
  left_inv e := by
    apply Subtype.ext
    exact Option.some_get _
  right_inv _ := rfl

namespace Record
variable (P : Record G u)

abbrev A := Base G P.hn
abbrev chord := Fin m ⊕ Aux K
abbrev Id := Option (Fin m) ⊕ (Fin m ⊕ Aux K)

def group : Fin m ≃ Fin (leftRows u).length := (P.lefts.number default).choose

theorem group_id (i : Fin m) :
    (leftRows u).getD (P.group i).val default = readRow G P.d (i,false) :=
  (P.lefts.number default).choose_spec i

def index := code P.A P.f P.group (auxBox.trans P.pos)

def ordered : CycleTree.Order P.A.basis P.f P.index :=
  order _ _ P.cut P.span

end Record
end Reservations.Paper.DirectedLP.PhysicalData
#print axioms Reservations.Paper.DirectedLP.PhysicalData.arranged
#print axioms Reservations.Paper.DirectedLP.PhysicalData.Record.ordered
