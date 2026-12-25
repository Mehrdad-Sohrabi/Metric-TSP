import Reservations.PathLeafAllowance
import Reservations.PathSingletonWitness

/-!
# Lemma 6.2, incidence resources at a vertex

At a private vertex we keep either all missing incidence, or at least
a unit and its leaf allowance. For an isolated vertex we keep two units.
The proof includes original articulations that now lie on bridges.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph Exposure
set_option maxHeartbeats 2400000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {U V : Piece n} {J : Finset (Piece n)}

def incidenceFunds (U : Piece n) := q.incidenceBase U + q.witnessPay U

theorem bridge_anchor (hj : J ∈ q.blocks.blocks) (hu : U ∈ J \ q.joints)
    (h2 : J.card = 2) (hc : connectedOn R.graph J) : ∃ V, q.Anchor U V := by
  have hm := (mem_sdiff.mp hu).1
  have hh : (J.erase U).card = 1 := by rw [card_erase_of_mem hm,h2]
  obtain ⟨B,hb⟩ := card_pos.mp (show 0 < (J.erase U).card by omega)
  obtain ⟨V,hv,ha,_⟩ := neighbor_of_reachable R.graph J hb
    (hc B (mem_erase.mp hb).2 U hm)
  refine ⟨V,q.blocks.sub _ hj hm,q.blocks.sub _ hj (mem_erase.mp hv).2,ha,?_⟩
  intro W hw he
  have hw' : W ∈ J.erase U := mem_erase.mpr
    ⟨he.ne.symm,q.private_neighbors hj hu (mem_filter.mpr ⟨hw,he⟩)⟩
  rw [card_le_one.mp hh.le V hv W hw']

theorem private_witness (hj : J ∈ q.blocks.blocks) (hu : U ∈ J \ q.joints)
    (ha : articulation R U) : (q.chosenAt U).Nonempty := by
  have hn : ¬∃ a, q.Safe U a := fun ⟨_,h⟩ => ha h.initial
  have h : ∃ S, q.Anchor U S := by
    rcases q.blocks.cases _ hj with hb|hb
    · exact q.bridge_anchor hj hu hb.1 hb.2
    exact q.find_anchor ⟨⟨J,mem_filter.mpr ⟨hj,hb⟩,hu⟩,hn⟩
  obtain ⟨S,hs⟩ := h
  obtain ⟨s,ht,h₁,h₂⟩ := q.last_exposure hs hn
  have hw : q.ExposureAt s U := by
    refine ⟨hs.final,?_,fun _ hh _ hv he => q.only_exposure hs.final ht h₁ h₂ hh hv he⟩
    by_contra hp
    exact h₁ fun V hv he => (hp ⟨V,hv,he.symm⟩).elim
  exact ⟨s,mem_filter.mpr ⟨ht,mem_filter.mpr ⟨q.witnesses_mem.mpr hw,hn⟩⟩⟩

theorem funds_floor (hx : x ∈ subtourLP n) (ho : U ∉ q.ordinary) :
    q.loss U - netArt R U + q.witnessPay U ≤ q.incidenceFunds U := by
  have h := q.available_base hx U
  rw [editAllowance,ite_eq_right ho,sub_zero] at h
  exact add_le_add h le_rfl

theorem funds_ordinary (hx : x ∈ subtourLP n) (ho : U ∈ q.ordinary) :
    q.loss U ≤ q.incidenceFunds U :=
  (q.ordinary_paid hx ho).trans (le_add_of_nonneg_right (q.witnessPay_nn _))

theorem funds_terminal (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (hu : U ∈ J \ q.joints) (ho : U ∉ q.ordinary) : 1 ≤ q.incidenceFunds U :=
  (q.private_terminal_paid hx hq hj hu ho).trans (add_le_add le_rfl
    (q.witnessPay_bound hx (q.blocks.sub _ (mem_filter.mp hj).1 (mem_sdiff.mp hu).1)))

theorem funds_joint (hx : x ∈ subtourLP n) (hj : U ∈ q.joints) :
    leafAllowance x U ≤ q.incidenceFunds U := by
  have hu := (mem_filter.mp hj).1
  linarith only [q.leaf_from_outer hx hu,q.exterior_le_loss hx hu,
    q.funds_floor hx (q.joint_not_ordinary hj),q.witnessPay_nn U]

theorem funds_nn (hx : x ∈ subtourLP n) (hu : U ∈ q.final) : 0 ≤ q.incidenceFunds U := by
  by_cases ho : U ∈ q.ordinary
  · exact (q.loss_nn hx hu).trans (q.funds_ordinary hx ho)
  linarith only [q.leaf_from_outer hx hu,q.leaf_nn hx hu,q.exterior_le_loss hx hu,
    q.funds_floor hx ho,q.witnessPay_nn U]

theorem funds_private (hx : x ∈ subtourLP n) (hj : J ∈ q.blocks.blocks)
    (hu : U ∈ J \ q.joints) :
    q.loss U ≤ q.incidenceFunds U ∨ 1 + leafAllowance x U ≤ q.incidenceFunds U := by
  by_cases ho : U ∈ q.ordinary
  · exact .inl (q.funds_ordinary hx ho)
  have hf := q.blocks.sub _ hj (mem_sdiff.mp hu).1
  have h := q.funds_floor hx ho
  by_cases ha : articulation R U
  · exact .inr (by linarith only [q.leaf_from_outer hx hf,h,
      q.witnessed_unit hx hf (q.private_witness hj hu ha)])
  rw [netArt,articulationFee,ite_eq_right ha] at h
  rcases le_or_gt (reserveFee R U) 0 with hr|hr
  · exact .inl (by linarith only [h,hr,q.allowance_nn hx hf,q.witnessPay_nn U])
  rw [leafAllowance]
  exact .inr (by linarith only [h,reserve_high hr,q.allowance_nn hx hf,q.witnessPay_nn U,
    q.exterior_le_loss hx hf,min_le_right (1:ℝ) ((cutSum x U - 2)/2)])

theorem funds_absent (hx : x ∈ subtourLP n) (hu : U ∈ q.final) (hz : q.frequency U = 0) :
    2 ≤ q.incidenceFunds U := by
  have ho : U ∉ q.ordinary := fun h => q.absent_unprotected hu hz
    (mem_filter.mp (mem_filter.mp h).1).2.2.2.1
  have h := q.funds_floor hx ho
  rw [netArt] at h
  by_cases ha : articulation R U
  · have ht : (2:ℝ) ≤ (q.chosenAt U).card := by exact_mod_cast q.singleton_two hu hz ha
    have hc : ((q.chosenAt U).card:ℝ) + R.outer U ≤ q.loss U + q.witnessPay U :=
      q.allWitnesses.child_payment hx hu
    linarith only [h,ht,hc,q.reserves_fit hx hu,q.allowance_nn hx hu]
  rw [articulationFee,ite_eq_right ha] at h
  rcases le_or_gt (reserveFee R U) 0 with hr|hr
  · linarith only [h,hr,q.allowance_nn hx hu,q.witnessPay_nn U,q.absent_two hx hu hz]
  linarith only [h,reserve_high hr,q.allowance_nn hx hu,q.witnessed_unit hx hu
    (q.singleton_one hu hz),R.child_excess hx (q.final_sub hu)]

end Reservations.Bands.Region.Schedule
