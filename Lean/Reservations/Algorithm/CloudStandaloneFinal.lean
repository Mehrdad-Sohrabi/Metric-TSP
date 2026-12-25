import CloudStandaloneWeights
import CloudStandalonePrinted
import CloudStandaloneRational
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
-- This statement has no schedule input. Instantiate the proof-only class locally.
attribute [local instance] Reservations.Bands.Schedules.fallback


/-! Every admissible assignment of rational coefficients has an ordered row encoding.
All such encodings satisfy the projection bound under the same polynomial-time map. -/
noncomputable section
namespace Reservations.Cover.CycleTree.Physical
open Finset TSPGap Paper.Fair Paper.Fair.Search Selection Selection.System
open scoped Classical
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 15600

variable {n : ℕ} {I K E : Type} {G : Groups n I K} (A : Physical G E)
    {f : Sides (I := I) (n := n)} [Fintype I] [Fintype E] {idx : A.Chord → ℕ}
    (o : CycleTree.Order A.basis f idx)

theorem rational_projection
    (span : Spans G Set.univ) (cut : A.Elementary f) (del : A.basis.Deletable)
    (weight : (A.Chord → F) → ℚ)
    (hn : ∀ a, ¬ (allRows A.basis f).Ordinary a → 0 ≤ weight a)
    (hz : ∀ a, ¬ (allRows A.basis f).Ordinary a →
      (∀ i, (allRows A.basis f).mark i ≠ a) → weight a = 0) :
    (∃ p : Book, A.WeightedInput o weight p) ∧
    ∀ p : Book, A.WeightedInput o weight p →
    (0.5453406 : ℝ) * (∑ a ∈ univ.erase 0, (weight a : ℝ)) ≤
      ∑ a ∈ univ.erase 0, (weight a : ℝ) *
        Parity.bit (Paper.Fair.mask o.system (signedMask p) a) := by
  refine ⟨?_,fun _ h => A.weighted_projection o span cut del h⟩
  obtain ⟨u,r,t,w,hu,single,hw,he⟩ :=
    o.system.split_rational (A.enumerates o span cut) weight hn hz
  obtain ⟨b,k,⟨B⟩⟩ := layout_exists (graph (labels A.basis.tree A.basis.chord))
  let e := Fintype.equivFin (Owners A.basis f)
  obtain ⟨p,row,own,h⟩ := rational_book o.system B (embed (labels A.basis.tree A.basis.chord))
    e u r t w
  exact ⟨p,b,_,k,B,e,row,own,(fun i => (u i : ℝ)),(fun j => (r j : ℝ)),
    (fun j => (t j : ℝ)),(fun j => (w j : ℝ)),h,hu,single,hw,he⟩

end Reservations.Cover.CycleTree.Physical
#print axioms Reservations.Cover.CycleTree.Physical.rational_projection
#print axioms Reservations.Paper.Fair.Search.signedMask_time
