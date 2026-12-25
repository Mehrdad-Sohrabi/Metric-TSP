import Reservations.CloudWallLinkRates
import Reservations.TariffChild
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Measure the off-pole loss once on the original shore. In particular
it is independent of the auxiliary witness and its eventual ancestor. -/
noncomputable section
namespace Reservations.Exterior.Proposals
open Finset TSPGap RecursiveTSP.Pricing Exchange Trees Trees.Conditioned Trees.Count
open scoped Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 6300
variable {n : ℕ} {x : Vec (n+1)} {D J A B W : Shore (n+1)}
  (hx : x ∈ subtourLP (n+1)) (μ : TreeDist n (internal x))

def outerLoss (D W : Shore (n+1)) :=
  ∑ e ∈ lifted (outer D W), (edgeMean μ e - conditionalEdge μ (Bands.rootFree D) e)

theorem outerLoss_eq {P T : Shore n} (pos : 0 < μ.probEvent (InducesTreeOn P)) (sub : T ⊆ P) :
    outerLoss μ (up P) (up T) = exitLoss hx μ P T pos := by
  rw [outerLoss,exitLoss_eq hx μ pos sub,show Bands.rootFree (up P) = P from
    Controls.Region.Stage.root_omit P]

theorem shared_original (hμ : IsMaxEntropyLimit μ)
    (hr : Fin.last n ∉ D) (side : Admissible.Side x D (Fin.last n) J)
    (small : ex x D ≤ 0.4) (hu : A ⊆ D) (hv : B ⊆ D) (hv' : Disjoint A B)
    (hU : A.Nonempty) (hV : B.Nonempty) (C : Shore (n+1))
    (hw : W ⊆ D) (wa : Disjoint W A) (wb : Disjoint W B) :
    0 ≤ outerLoss μ D W ∧ outerLoss μ D W ≤ ex x D/2 ∧
    ∃ p q, Rates x D J C A B (expected hx μ D J C A B) p q ∧
      (pairSum x A J - p.link) + (pairSum x B J - q.link) + outerLoss μ D W ≤
        (ex x D + ex x J)/2 := by
  let P := Bands.rootFree D
  let I := Bands.rootFree J
  let U := Bands.rootFree A
  let V := Bands.rootFree B
  let T := Bands.rootFree W
  have p : up P = D := Bands.lift_back hr
  have i : up I = J := Bands.lift_back side.root
  have u : up U = A := Bands.lift_back (fun h => hr (hu h))
  have v : up V = B := Bands.lift_back (fun h => hr (hv h))
  have w : up T = W := Bands.lift_back (fun h => hr (hw h))
  have pull {L R : Shore n} (h : up L ⊆ up R) : L ⊆ R := by
    intro a ha
    obtain ⟨b,hb,he⟩ := mem_image.mp (h (mem_image_of_mem _ ha))
    exact Fin.castSucc_injective _ he ▸ hb
  have apart {L R : Shore n} (h : Disjoint (up L) (up R)) : Disjoint L R :=
    disjoint_left.mpr fun _ ha hb => disjoint_left.mp h (mem_image_of_mem _ ha) (mem_image_of_mem _ hb)
  rw [← p,← i] at side
  rw [← p] at small
  rw [← u,← p] at hu
  rw [← v,← p] at hv
  rw [← w,← p] at hw
  rw [← u,← v] at hv'
  rw [← w,← u] at wa
  rw [← w,← v] at wb
  rw [← u] at hU
  rw [← v] at hV
  have hp : P.Nonempty := image_nonempty.mp (hU.mono hu)
  have pos := tree_probability_pos hx μ P hp (show excess x P < 2 from
    lt_of_le_of_lt small (by norm_num))
  obtain ⟨p₀,q₀,rates,bound⟩ := shared_rates hx μ hμ hp (image_nonempty.mp side.ne)
    (apart side.off) (pull hu) (pull hv) (apart hv'.symm) (image_nonempty.mp hU)
    (image_nonempty.mp hV) side small C
  rw [← p,← i,← u,← v,← w,outerLoss_eq hx μ pos (pull hw)]
  exact ⟨exitLoss_nn hx μ hμ hp pos (pull hw),exitLoss_le hx μ hμ hp pos (pull hw),
    p₀,q₀,rates,bound pos (pull hw) (apart wa) (apart wb)⟩

end Reservations.Exterior.Proposals
#print axioms Reservations.Exterior.Proposals.shared_original
