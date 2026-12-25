import CloudStandaloneGraph
import Reservations.FirstGraph
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
-- This statement has no schedule input. Instantiate the proof-only class locally.
attribute [local instance] Reservations.Bands.Schedules.fallback


/-! A rational row table represents the weighted instance independently of the answer.
A row can occur repeatedly and a group sum can also be an ordinary row. -/
noncomputable section
namespace Reservations.Cover.CycleTree.Physical
open Finset TSPGap Paper.Fair Paper.Fair.Search Selection Selection.System
open scoped Classical
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 14500

variable {n : ℕ} {I K E : Type} {G : Groups n I K} (A : Physical G E)
    {f : Sides (I := I) (n := n)} [Fintype I] [Fintype E] {idx : A.Chord → ℕ}
    (o : CycleTree.Order A.basis f idx)

def WeightedInput (weight : (A.Chord → F) → ℚ) (p : Book) : Prop :=
  ∃ (b m k : ℕ) (B : Paper.SignedJoin.Layout (graph (labels A.basis.tree A.basis.chord)) b k)
    (e : Owners A.basis f ≃ Fin m) (row : Option I ⊕ A.Chord → Row)
    (own : Owners A.basis f → Owner)
    (u : Option I ⊕ A.Chord → ℝ) (r t w : Owners A.basis f → ℝ),
    Reads p o.system e B (embed (labels A.basis.tree A.basis.chord))
      (o.system.ordinary u r t) w row own ∧
    o.system.UnmarkedSupport u ∧ o.system.Single u ∧ (∀ j, 0 ≤ w j) ∧
    ∀ g : (A.Chord → F) → ℝ,
      (∑ a ∈ univ.erase 0, (weight a : ℝ) * g a) = o.system.evaluation u r t w g

theorem weighted_projection
    (span : Spans G Set.univ) (cut : A.Elementary f) (del : A.basis.Deletable)
    {weight : (A.Chord → F) → ℚ} {p : Book} (h : A.WeightedInput o weight p) :
    (0.5453406 : ℝ) * (∑ a ∈ univ.erase 0, (weight a : ℝ)) ≤
      ∑ a ∈ univ.erase 0, (weight a : ℝ) *
        Parity.bit (Paper.Fair.mask o.system (signedMask p) a) := by
  obtain ⟨b,m,k,B,e,row,own,u,r,t,w,read,hu,hs,hw,eq⟩ := h
  have bound := A.signed_projection o span cut del read hu hs hw
  unfold System.val at bound
  rw [←eq,←eq] at bound
  simpa only [mul_one] using bound

end Reservations.Cover.CycleTree.Physical
#print axioms Reservations.Cover.CycleTree.Physical.weighted_projection
