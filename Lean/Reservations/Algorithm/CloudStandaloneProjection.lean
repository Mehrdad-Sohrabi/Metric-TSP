import CloudSignFinal
import CloudStandaloneTime
import CloudStandaloneBest
import CloudStandaloneUnits
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
-- This statement has no schedule input. Instantiate the proof-only class locally.
attribute [local instance] Reservations.Bands.Schedules.fallback


/-! The signed projection, with the input expressed by its ordered occurrence rows.
The answer consists of the selected chord coordinates. -/
namespace Reservations.Paper.Fair.Search
open Finset Selection Selection.System TSPGap Parity DirectedLP SignedJoin
open Turing Turing.MultiTapeTM Flex
open Cover.CycleTree (Physical Live graph embed)
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 12000

def chooseMask (menu : Book → Rows) (p : Book) : Bits :=
  bestMask maskScore recoverMask p (menu p)

def signedMask := chooseMask (candidates projectRows (Select.outputs exactSolver compress))

attribute [local irreducible] projectRows Select.outputs compress exactSolver encList encRat encPair
  candidates maskScore recoverMask bestMask

theorem chooseMask_poly {menu : Book → Rows} (hc : ComputableInPolyTime menu bookEnc nodesCode) :
    ComputableInPolyTime (chooseMask menu) bookEnc nodeCode := by
  unfold chooseMask
  have hm := bestMask_poly (score:=maskScore) (recover:=recoverMask)
    maskScore_poly recoverMask_poly
  have hi : ComputableInPolyTime (fun p : Book => p) bookEnc bookEnc := ComputableInPolyTime.id'
  exact hm.comp (hi.prod hc)

theorem signedMask_poly : ComputableInPolyTime signedMask bookEnc nodeCode :=
  chooseMask_poly (candidates_poly projectRows_poly second_poly)

theorem signedMask_time :
    ∃ cert : TM2ComputableInPolyTime bookEnc nodeCode signedMask, ∀ i, Finite (cert.tm.Γ i) :=
  compile signedMask_poly

noncomputable section
open scoped Classical
variable {I J A V : Type} [AddCommGroup A] [Module F A] [Fintype I] [Fintype J] [Fintype A]
    [Fintype V] {D : System I J A} {l : I → V × V} [Fintype (Live l)]
    {n m k : ℕ} {B : Layout (graph l) n k} {e : J ≃ Fin m} {p : Book}
    {u : I → ℝ} {r t w : J → ℝ} {row : I → Row} {own : J → Owner}

theorem Reads.signedMask_spec
    (h : Reads p D e B (embed l) (D.ordinary u r t) w row own)
    (hg : Physical.Evidence D l) (hb : ∀ i, D.Below D.n (D.raw i))
    (units : ∀ k, k < D.n → D.test k ≠ 0 → ∃ i, query D i = [k])
    (hu : D.UnmarkedSupport u) (single : D.Single u) (hw : ∀ j, 0 ≤ w j) :
    (0.5453406 : ℝ) * D.evaluation u r t w (fun _ => 1) ≤
      D.val u r t w (mask D (signedMask p)) := by
  obtain ⟨z,hz,y,hy,le⟩ := h.candidates_spec projectRows_correct
    (second_of_comparison Select.comparison_bound) hg hb hu single hw
  have e := h.recoverMask_val hg.regular hb units hy u r t w
  have best : maskScore p (recoverMask p z) ≤ maskScore p (signedMask p) :=
    le_bestMask maskScore recoverMask p hz
  have bound := Rat.cast_le (K := ℝ) |>.mpr best
  rw [h.maskScore_eq,h.maskScore_eq,e] at bound
  exact le.trans bound

end
end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.signedMask_time
#print axioms Reservations.Paper.Fair.Search.Reads.signedMask_spec
