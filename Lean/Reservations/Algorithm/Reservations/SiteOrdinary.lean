import Reservations.SitePoolSum
import Reservations.SiteVolumeCaps
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Ordinary directional income, with actual incidence and capacity bounds -/
noncomputable section
namespace Reservations.Assembly.SiteRequests
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open Bands.Region.Schedule
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} (Z : SiteRequests L) {C : ChildTrees D}

theorem gamma_nn : (0:ℝ) ≤ gamma := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ gamma)
theorem sigma_nn : (0:ℝ) ≤ Sites.σ := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ Sites.σ)
theorem y_le_plus : (y:ℝ) ≤ Sites.yPlus := by exact_mod_cast (by decide +kernel : y ≤ Sites.yPlus)

def incoming (i : Fin L.m) (U : Piece (n+1)) :=
  if cutSum x U - 2 ≤ (Sites.yPlus:ℝ) ∧
    ((L.trial i).z < (k0:ℝ) ∨ highSingle L i ∧ U = smallerEnd L i)
    then max 0 (Z.pool i U) else 0

def inTotal (i : Fin L.m) := Z.incoming i (L.U i) + Z.incoming i (L.V i)
def ordinary (i : Fin L.m) := (gamma:ℝ)*Z.total i + (gamma:ℝ)/2*Z.inTotal i

theorem incoming_bounds (i : Fin L.m) (U : Piece (n+1)) :
    0 ≤ Z.incoming i U ∧ Z.incoming i U ≤ max 0 (Z.pool i U) := by
  rw [incoming]
  split <;> constructor <;> first | exact le_rfl | exact le_max_left ..

theorem incoming_le_total (i : Fin L.m) {U : Piece (n+1)} (hu : U ∈ (L.step i).ends) :
    Z.incoming i U ≤ Z.inTotal i := by
  rw [inTotal]
  have hh : U = L.U i ∨ U = L.V i := (mem_insert.mp hu).imp_right mem_singleton.mp
  rcases hh with rfl|rfl
  · exact le_add_of_nonneg_right (Z.incoming_bounds _ _).1
  exact le_add_of_nonneg_left (Z.incoming_bounds _ _).1

theorem inTotal_nn (i : Fin L.m) : 0 ≤ Z.inTotal i :=
  add_nonneg (Z.incoming_bounds i _).1 (Z.incoming_bounds i _).1

theorem ordinary_nn (i : Fin L.m) : 0 ≤ Z.ordinary i :=
  add_nonneg (mul_nonneg gamma_nn (Z.total_nonneg i))
    (mul_nonneg (div_nonneg gamma_nn (by norm_num)) (Z.inTotal_nn i))

variable {Z}
namespace Selection
variable (H : Z.Selection) (E : H.plan.Placed C)

theorem ordinary_funded (i : Fin L.m) :
    Z.ordinary i = (gamma:ℝ)*(H.outgoing i (L.U i) + H.outgoing i (L.V i)) +
      (gamma:ℝ)/2*(Z.incoming i (L.U i)+Z.incoming i (L.V i)) := by
  rw [H.outgoing_total]
  rfl

theorem fixed_nn (i : Fin L.m) : 0 ≤ H.fixed E i :=
  (mul_nonneg sigma_nn (Z.total_nonneg i)).trans (H.fixed_min E i)

include E in
theorem eligible (i : Fin L.m) {U : Piece (n+1)} (hu : U ∈ (L.step i).ends) :
    0 ≤ H.outgoing i U ∧ H.outgoing i U ≤ 2 ∧
    H.outgoing i U ≤ HeadSite.outgoingCredit C L (L.site i) U ∧
    0 ≤ Z.incoming i U ∧ Z.incoming i U ≤ 1 ∧
    Z.incoming i U ≤ HeadSite.incomingCredit C (L.site i) U ∧
    H.outgoing i U + Z.incoming i U ≤ 3 ∧
    ((Sites.yPlus:ℝ) < cutSum x U - 2 → Z.incoming i U = 0) := by
  obtain ⟨hn,hb⟩ := Z.incoming_bounds i U
  refine ⟨H.outgoing_nn _ _,H.outgoing_cap _ _,H.outgoing_paid E _ _,hn,
    hb.trans (H.incoming_cap i hu),hb.trans (H.incoming_paid E i hu),
    ?_,fun h => ?_⟩
  · linarith only [hb,H.root_cap i hu]
  rw [incoming,ite_eq_right (fun hp => h.not_ge hp.1)]

end Selection

end Reservations.Assembly.SiteRequests
