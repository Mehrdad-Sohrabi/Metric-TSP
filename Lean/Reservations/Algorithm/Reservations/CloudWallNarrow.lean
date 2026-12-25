import Reservations.CloudWallWide
import Reservations.CloudWallLifted
import Reservations.CloudWallPhysical
import Reservations.CloudWallRaised
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The two alternatives on the actual sampled tree law with an explicit off-pole loss, including genuine original shores. -/
noncomputable section
namespace Reservations.Exterior.Proposals.Small.Mid
open Real HeadPole Laminar.HeadTripod.Middle
set_option maxHeartbeats 3200000
set_option maxRecDepth 6400

open Finset TSPGap Exchange Admissible Trees
open scoped Classical
variable {n : ℕ} {x : Vec (n+1)} {P I C U V W : Shore (n+1)}
  (hx : x ∈ subtourLP (n+1)) (μ : TreeDist n (internal x))

theorem narrow_enhanced (hμ : IsMaxEntropyLimit μ)
    (G : Domain x (Fin.last n) P I U V) {u t z : ℝ}
    (lo : 0.282 ≤ ex x P) (hu : u = 1/2-t+z) (hz : z = reserve x P U V + fees x P U V)
    (ht : z ≤ t) (ht' : t ≤ 0.287) (highShare : 0.26 ≤ u)
    (cases : witnessI x P I C U V u ∨ witnessY x P I U V u)
    (hw : W ⊆ P) (wu : Disjoint W U) (wv : Disjoint W V) :
    0 ≤ outerLoss μ P W ∧ outerLoss μ P W ≤ ex x P/2 ∧
    min (firstPrice (ex x P) t z) (raisedPrice (ex x P) t z (outerLoss μ P W)) - t ≤
      (Column.K:ℝ) * expected hx μ P I C U V + pairSum x P (I \ C) := by
  obtain ⟨nn,cap,p,q,R,used⟩ := shared_original hx μ hμ G.free G.side
    G.cap G.left G.right G.sep G.une G.vne C hw wu wv
  have h := G.wide_data hx R lo hu hz ht ht' highShare
  refine ⟨nn,cap,le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_left (rates_term R) (by norm_num [Column.K])) le_rfl)⟩
  rcases cases with hi|hy
  · exact (sub_le_sub (min_le_left _ _) le_rfl).trans (first_wide h (from_witness_I hi p q))
  refine (sub_le_sub (min_le_right _ _) le_rfl).trans (raised_restore h ?_ nn cap used)
  constructor <;> dsimp only [physical,Pole.y]
  · rw [G.broke]; exact hy.1
  rw [G.swap.broke]; exact hy.2

end Reservations.Exterior.Proposals.Small.Mid
#print axioms Reservations.Exterior.Proposals.Small.Mid.narrow_enhanced
