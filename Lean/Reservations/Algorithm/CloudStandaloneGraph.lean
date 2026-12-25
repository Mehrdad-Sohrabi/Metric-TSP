import CloudStandaloneProjection
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
-- This statement has no schedule input. Instantiate the proof-only class locally.
attribute [local instance] Reservations.Bands.Schedules.fallback


/-! Signed projection for the physical occurrence graph with its given tree and ordering. -/
noncomputable section
namespace Reservations.Cover.CycleTree.Physical
open Finset TSPGap Paper.Fair Paper.Fair.Search Selection Selection.System
open Paper.DirectedLP Paper.SignedJoin
open scoped Classical
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 14500

variable {n : ℕ} {I K E : Type} {G : Groups n I K} (A : Physical G E)
    {f : Sides (I := I) (n := n)} [Fintype I] [Fintype E] {idx : A.Chord → ℕ}
    (o : CycleTree.Order A.basis f idx)

theorem chord_bound (a : A.Chord → F) : o.system.Below o.system.n a := by
  intro k hk
  have hn : ¬ ∃ j, idx j = k := by
    rintro ⟨j,rfl⟩
    exact Nat.not_succ_le_self _ (hk.trans (le_sup (mem_univ j)))
  change testAt idx k a = 0
  simp [testAt,hn]

theorem signed_projection
    (span : Spans G Set.univ) (cut : A.Elementary f) (del : A.basis.Deletable)
    {b m k : ℕ} {B : Paper.SignedJoin.Layout (graph (labels A.basis.tree A.basis.chord)) b k}
    {e : Owners A.basis f ≃ Fin m} {p : Book}
    {u : Option I ⊕ A.Chord → ℝ} {r t w : Owners A.basis f → ℝ}
    {row : Option I ⊕ A.Chord → Row} {own : Owners A.basis f → Owner}
    (h : Reads p o.system e B (embed (labels A.basis.tree A.basis.chord))
      (o.system.ordinary u r t) w row own)
    (hu : o.system.UnmarkedSupport u) (single : o.system.Single u) (hw : ∀ j, 0 ≤ w j) :
    (0.5453406 : ℝ) * o.system.evaluation u r t w (fun _ => 1) ≤
      o.system.val u r t w (Paper.Fair.mask o.system (signedMask p)) :=
  h.signedMask_spec (A.evidence o span cut del inferInstance inferInstance inferInstance inferInstance)
    (fun i => A.chord_bound o _) o.active_units hu single hw

end Reservations.Cover.CycleTree.Physical
#print axioms Reservations.Cover.CycleTree.Physical.signed_projection
