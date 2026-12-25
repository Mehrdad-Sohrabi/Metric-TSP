import Reservations.PathLeafBills

/-!
# Lemma 6.2, components consisting entirely of leaves at one joint

Here no spare block incidence is available. The component cut suffices
if the joint keeps its missing incidence. Otherwise the excess at that
joint is smaller than its missing incidence and all the leaf interior
cuts together supply at least two units.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph Exposure
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {U : Piece n} {J : Finset (Piece n)}

theorem leaf_cut (hx : x ∈ subtourLP n) (hb : J ∈ q.bills U) :
    2 ≤ (∑ V ∈ J \ q.joints, q.loss V) + ∑ V ∈ J \ q.joints, q.bond q.F U V := by
  obtain ⟨hm,he,_⟩ := mem_filter.mp hb
  obtain ⟨hj,hu⟩ := q.member_iff.mp hm
  have hn : (J \ q.joints).Nonempty := by
    have h := card_inter_add_card_sdiff J q.joints
    rw [he,card_singleton] at h
    have h₂ := q.blocks.size_two hj
    exact card_pos.mp (by omega)
  have hc := q.exposure_two hx (sdiff_subset.trans (q.blocks.sub _ hj)) hn
    (fun h => (mem_sdiff.mp (h (q.blocks.sub _ hj hu))).2 (q.bill_joint hb))
  linarith only [q.leaf_eq hj he,hc]

theorem leaf_group (hx : x ∈ subtourLP n) (hu : U ∈ q.joints)
    (he : q.bills U = q.memberOf U) :
    2*(q.frequency U:ℝ) ≤
      (∑ V ∈ q.interiors U, q.loss V) + (cutSum x U - q.loss U) := by
  have h := sum_le_sum (s := q.memberOf U) fun J hj =>
    q.leaf_cut hx (U := U) (J := J) (he.symm ▸ hj)
  rw [sum_const,nsmul_eq_mul,mul_comm,sum_add_distrib,← sum_biUnion (q.interiors_disjoint U),
    ← sum_biUnion (q.interiors_disjoint U)] at h
  have hb : (∑ V ∈ q.interiors U, q.bond q.F U V) ≤ q.reception q.F U :=
    sum_le_sum_of_subset_of_nonneg (q.interiors_sub U) fun _ _ _ => q.bond_nn hx _ _ _
  rw [(q.reception_full U).resolve_right (not_not.mpr (mem_filter.mp hu).1)] at hb
  exact h.trans (add_le_add le_rfl hb)

theorem star_paid (hx : x ∈ subtourLP n) (hq : q.Full) (hc : q.NeedsCut)
    (hu : U ∈ q.joints) (he : q.bills U = q.memberOf U) :
    q.fee U ≤ (q.frequency U:ℝ) - 2 + q.incidenceFunds U := by
  have hj (J) (h : J ∈ q.memberOf U) : J ∈ q.bills U := he.symm ▸ h
  have hp : (∑ V ∈ q.interiors U, q.loss V) ≤ ∑ J ∈ q.memberOf U, q.privateSum J := by
    rw [interiors,sum_biUnion (q.interiors_disjoint U)]
    refine sum_le_sum fun J hJ => sum_le_sum fun V hv => ?_
    exact q.private_loss hx (q.member_iff.mp hJ).1 hv (mem_filter.mp (hj J hJ)).2.2
  rw [fee,he,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one]
  change (q.frequency U:ℝ) - _ ≤ _
  rcases le_or_gt (q.loss U) (q.incidenceFunds U) with hl|hl
  · have hs := q.star_lower hx hc hu (fun J h => (mem_filter.mp (hj J h)).2.1)
      (fun J h => q.bill_not_complex hx hq (hj J h))
    linarith only [hp,hs,hl]
  have hf := (mem_filter.mp hu).1
  have ht : cutSum x U - 2 < q.loss U := by
    by_contra! h
    linarith only [hl,q.netArt_of_quiet hx hf h,q.witnessPay_nn U,
      q.funds_floor hx (q.joint_not_ordinary hu)]
  have hn : (2:ℝ) ≤ q.frequency U := by exact_mod_cast (mem_filter.mp hu).2
  linarith only [q.leaf_group hx hu he,hp,ht,hn,q.funds_nn hx hf]

end Reservations.Bands.Region.Schedule
