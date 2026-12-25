import CloudCoverCanonicalOwners
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Collect all signed contributions in the rational metric, including
the mark and both primary discounts and every repeated extra. -/
namespace Reservations.Paper.DirectedLP.PhysicalData
open Fair

abbrev Source := MatrixInput × Grouped

def sheet (x : Source) : Sheet := (x.1.1,x.2)
def coin (x : Source) (e : ℕ) := matrixAt x.1 (coordinates x.1.1 e)

def markTerm (x : Source) (z : Bits) (v : LinkedRow) : ℚ :=
  if paired (sheet x) v == z then coin x v.2.2 else 0

def leftTerm (x : Source) (z : Bits) (v : LinkedRow) : ℚ :=
  if form (sheet x) (plant x.1.1 v) == z then coin x v.2.1.1 - coin x v.2.2 else 0

def rightTerm (x : Source) (z : Bits) (v : LinkedRow) : ℚ :=
  if form (sheet x) (mate x.1.1 v) == z then coin x v.2.1.2 - coin x v.2.2 else 0

def extraTerm (x : Source) (z : Bits) (i : ℕ) : ℚ :=
  if form (sheet x) (loose (sheet x) i) == z then coin x (x.2.2.getD i 0) else 0

def aggregate (x : Source) (z : Bits) : ℚ :=
  let l := leftRows x.2
  (l.map (markTerm x z)).sum - (l.map (leftTerm x z)).sum - (l.map (rightTerm x z)).sum -
    ((List.range x.2.2.length).map (extraTerm x z)).sum

end Reservations.Paper.DirectedLP.PhysicalData

noncomputable section
namespace Reservations.Paper.DirectedLP.PhysicalData
open Finset TSPGap Cover Cover.CycleTree Purchase Paths.Graphic
open scoped Classical
set_option maxHeartbeats 1750000
set_option maxRecDepth 9200

variable {n m : ℕ} {K : Type} [Fintype K] {G : Groups n (Fin m) K}
    {u : Grouped} {c : Vec n} {budget : ℝ}

namespace Record
variable (P : Record G u)

abbrev R := P.A.rows P.f

theorem primary_form (i : Fin m) :
    form (n,u) (plant n (P.lowRow i)) = P.view (P.R.left i) := by
  rw [P.plant_eq]
  exact P.form_eq (.inl (some i))

theorem partner_form (i : Fin m) :
    form (n,u) (mate n (P.lowRow i)) = P.view (P.R.right i) := by
  rw [P.mate_eq]
  exact P.form_eq (.inr (.inl i))

def auxiliary (k : K) : {e // e ≠ P.A.root} := ⟨some k,by change some k ≠ none; simp⟩

theorem extra_raw (k : K) : P.D.raw (.inr (.inr (P.auxiliary k))) = P.R.extra k := by
  have hk : P.A.keep k ≠ P.A.root := (P.auxiliary k).property
  funext j
  change raw P.f P.A.basis.chord (.inr (.inr (P.auxiliary k))) j = P.A.extraRow P.f (P.A.keep k) j
  cases j with
  | inl i => simp [raw,Physical.extraRow,hk]
  | inr e =>
    have eq : e = P.auxiliary k ↔ P.A.keep k = e.val :=
      ⟨fun h => congrArg Subtype.val h.symm,fun h => Subtype.ext h.symm⟩
    simp [raw,Physical.extraRow,hk,eq]

theorem extra_form (k : K) :
    form (n,u) (loose (n,u) (P.pos k).val) = P.view (P.R.extra k) := by
  have he : loose (n,u) (P.pos k).val = P.cord (.inr (P.auxiliary k)) := P.loose_eq (P.auxiliary k)
  rw [he,← P.extra_raw]
  exact P.form_eq (.inr (.inr (P.auxiliary k)))

theorem mark_form (i : Fin m) : paired (n,u) (P.lowRow i) = P.view (P.R.mark i) := by
  rw [P.paired_eq,sum_eq]

theorem coin_eq (d : Prices n) (e : Edge n) :
    coin (input d,u) (Scan.number e+1) = d e := by
  change matrixAt (input d) (coordinates n _) = _
  rw [ends_names,matrixAt_spec,← ends_edge]

end Record
end Reservations.Paper.DirectedLP.PhysicalData
#print axioms Reservations.Paper.DirectedLP.PhysicalData.Record.extra_form
