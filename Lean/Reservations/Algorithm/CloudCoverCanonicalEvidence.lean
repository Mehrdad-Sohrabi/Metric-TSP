import CloudCoverFairProjected
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Bundle the geometric properties required by the three
comparisons. Transport along uniqueness of Fintype handles the
specialized optional-extra representation of the physical graph. -/
noncomputable section
namespace Reservations.Cover.CycleTree.Physical
open Finset TSPGap Paper.Fair Selection.System Selection.System.Transfer Selection.System.Transfer.Isolated
open scoped Classical
set_option maxHeartbeats 1700000
set_option maxRecDepth 9000

structure Evidence {I J A V : Type} [AddCommGroup A] [Module Parity.F A]
    [Fintype I] [Fintype J] [Fintype V] (D : Selection.System I J A) (l : I → V × V)
    [Fintype (Live l)] : Prop where
  graphic : Parity.Cographic (graph l) (embed l) D.raw
  actual : Represents l D.raw univ
  distinct : D.Distinct
  regular : D.Regular
  generators : D.EarlierGenerators
  rest : D.ChildRestriction
  slots : ∀ j i, D.Top (D.ht j) (D.raw i) → ∃ b, i = D.slot j b
  transfers : ∃ (Z : D.Family) (N : J → Totals)
    (P : Transfers Z N), SelectiveScan.RawCounts Z N ∧
      ShiftBound D (fun j => (P.source j).shift) adjustmentLimit

variable {n : ℕ} {I K E : Type} {G : Groups n I K} (A : Physical G E)
    {f : Sides (I := I) (n := n)} [Fintype I] [Fintype E] {idx : A.Chord → ℕ}
    (o : CycleTree.Order A.basis f idx)

abbrev chordFT : Fintype A.Chord := inferInstance
abbrev idFT : Fintype (Option I ⊕ A.Chord) := inferInstance
abbrev ownerFT (f : Sides (I:=I) (n:=n)) : Fintype (Owners A.basis f) := inferInstance
abbrev liveFT : Fintype (Live (labels A.basis.tree A.basis.chord)) := inferInstance

theorem evidence (span : Spans G Set.univ) (cut : A.Elementary f) (del : A.basis.Deletable)
    (hC : Fintype A.Chord) (hI : Fintype (Option I ⊕ A.Chord))
    (hJ : Fintype (Owners A.basis f)) (hL : Fintype (Live (labels A.basis.tree A.basis.chord))) :
    letI := hC
    letI := hI
    letI := hJ
    letI := hL
    Evidence o.system (labels A.basis.tree A.basis.chord) := by
  have hc : hC = A.chordFT := Subsingleton.elim _ _
  have hi : hI = A.idFT := Subsingleton.elim _ _
  have hj : hJ = A.ownerFT f := Subsingleton.elim _ _
  have hl : hL = A.liveFT := Subsingleton.elim _ _
  subst hC hI hJ hL
  exact ⟨A.system_cographic o span cut,A.actual o span cut,A.system_distinct o del cut,
    A.regular o span cut,o.earlier_generators,o.child_restriction (A.childLaw o span cut del),
    fun _ _ h => A.marked_top o span cut h,A.local_transfers o span cut del⟩

end Reservations.Cover.CycleTree.Physical
#print axioms Reservations.Cover.CycleTree.Physical.evidence
