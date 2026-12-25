import Reservations.SitePairQuota
import Reservations.SiteEnabled
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Ordinary prices including the incoming mate portion (§§8,12) -/
noncomputable section
namespace Reservations.Assembly.SiteRequests.Selection
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
set_option maxHeartbeats 2950000
set_option maxRecDepth 6500
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {Z : SiteRequests L} {a : Fin L.m → ℝ} (H : Z.Selection)
  {rx : RationalData x}

theorem zero_incoming (ha : FarDirections L a) (i : Fin L.m) {U : Piece (n+1)}
    (hu : U ∈ (L.step i).ends) (h0 : H.outgoing i U + farPortion L a i U = 0) :
    Z.incoming i U = 0 := by
  have hp := (Z.incoming_bounds i U).2.trans
    (max_le (H.outgoing_nn i U) (H.assigned_le i hu))
  exact le_antisymm (by linarith only [hp,h0,far_nonnegative ha i U]) (Z.incoming_bounds i U).1

theorem add_without_mate (ha : FarDirections L a) {i : Fin L.m}
    (hn : ¬ upperPair L rx i) {U : Piece (n+1)} (hu : U ∈ (L.step i).ends) :
    H.enabledAdd (farPortion L a) (enabled L rx) (pairPortion L rx) i U = H.suppressedAdd (farPortion L a) i U := by
  unfold enabledAdd suppressedAdd rootAdd headAdd enabled pairPortion
  simp only [hn,false_and,not_false_eq_true,and_true,ite_false,add_zero]
  by_cases h0 : H.outgoing i U + farPortion L a i U = 0
  · rw [H.zero_incoming ha i hu h0]
    simp [h0,HeadSite.surcharge]
  simp only [h0,ite_false]
  by_cases hr : Fin.last n ∈ U <;> simp [hr,HeadT1.rootOrRestore]

theorem net_without_mate (ha : FarDirections L a) {i : Fin L.m}
    (hn : ¬ upperPair L rx i) : H.enabledNet (farPortion L a) (enabled L rx) (pairPortion L rx) i = H.suppressedNet (farPortion L a) i := by
  rw [enabledNet,suppressedNet,
    H.add_without_mate ha hn (show L.U i ∈ (L.step i).ends from mem_insert_self _ _),
    H.add_without_mate ha hn (show L.V i ∈ (L.step i).ends from
      mem_insert_of_mem (mem_singleton_self _))]
  simp [pairPortion,hn]

theorem enabled_small (a : Fin L.m → ℝ) (rx : RationalData x) (i : Fin L.m) :
    H.enabledAdd (farPortion L a) (enabled L rx) (pairPortion L rx) i (smallerEnd L i) ≤ H.liveRefund a i (smallerEnd L i) +
      (chi:ℝ)*max 0 (HeadSite.halfExtra (smallEx L i)) := by
  have hc : (0:ℝ) ≤ chi := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ chi)
  have hn : ¬enabled L rx i (smallerEnd L i) := fun h => smaller_ne_larger L i h.2
  rw [enabledAdd,liveRefund,HeadT1.refund]
  simp only [endpoint_excess x _ (smallerEnd_spec L i).2 (high_small_nn L i),
    hn,not_false_eq_true,and_true]
  by_cases hr : Fin.last n ∈ smallerEnd L i
  · simp only [hr,ite_true,mul_zero,ite_self,zero_add]
    exact mul_nonneg hc (le_max_left ..)
  simp only [hr,ite_false,HeadSite.surcharge]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by split; exacts [le_rfl,le_max_left ..]) hc)

theorem enabled_large (a : Fin L.m → ℝ) {i : Fin L.m} (hi : upperPair L rx i) :
    H.enabledAdd (farPortion L a) (enabled L rx) (pairPortion L rx) i (largerEnd L i) = largeRefund L i := by
  have hk : (k0:ℝ) ≤ (L.trial i).z := Incidence.paperPolicy.ordered'.trans hi.1.1
  have hen : enabled L rx i (largerEnd L i) := ⟨hi,rfl⟩
  rw [enabledAdd,largeRefund,HeadT1.refund]
  simp [hen,pairPortion,(smaller_ne_larger L i).symm,incoming,hk.not_gt,HeadSite.surcharge]

theorem net_with_mate (a : Fin L.m → ℝ) {i : Fin L.m} (hi : upperPair L rx i) :
    H.enabledNet (farPortion L a) (enabled L rx) (pairPortion L rx) i ≤ H.liveRefund a i (smallerEnd L i) + largeRefund L i +
      (chi:ℝ)*max 0 (HeadSite.halfExtra (smallEx L i)) - Z.ordinary i -
      (gamma:ℝ)*a i - (gamma:ℝ)*pairPortion L rx i (smallerEnd L i)/2 := by
  have he : H.enabledAdd (farPortion L a) (enabled L rx) (pairPortion L rx) i (L.U i) + H.enabledAdd (farPortion L a) (enabled L rx) (pairPortion L rx) i (L.V i) = H.enabledAdd (farPortion L a) (enabled L rx) (pairPortion L rx) i (smallerEnd L i) + H.enabledAdd (farPortion L a) (enabled L rx) (pairPortion L rx) i (largerEnd L i) := by
    unfold smallerEnd largerEnd
    split
    · rfl
    rw [add_comm]
    rfl
  rw [enabledNet,he,H.enabled_large a hi,far_split,pairPortion_split]
  linarith only [H.enabled_small a rx i]

end Reservations.Assembly.SiteRequests.Selection
