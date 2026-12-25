import Reservations.SiteClassData

/-!
# The members' charges at the draft's own bills

`MemberCharges.memberCharge` charges a removed member of excess `e` the amount
`c_Qχ(e + min(e,2))`, which `removedPhi_le` obtains from the regional bill `phiBill` by
`phiBill_le_double`. That is the draft's charge in the one-small-member case at high rates, but
at medium sites the draft charges the exterior prices `S_b j + S e` (§pair:proof, "Medium
rates"), and the medium comparison fails with `2c_Qχ(j+e)`: at `z = κ₀`, `j = y`, `e = 1` the
margin is about `-1.15`. This file keeps the bill:

* `removedPhi_le_bill`, `removedPhi_sites_bill`: the removed regions' leftover is at most
  `atSites L memberBill` with `memberBill = c_Qχ(phiBill e_U + phiBill e_V) ≤ memberCharge`;
* `memberBill_medium`: at a medium site `memberBill ≤ S_b j + S e` (`phiBill e ≤ φ₀e` up to `y`,
  and `phiBill e ≤ max(φ₀, B_{r_H}(1)) e` up to one);
* `mediumBills_site`: with `MediumIncrementData`, `siteCharge + memberBill ≤ -γj/2`, so the medium
  member class closes with a nonpositive site credit;
* `twoSmallBills_site`: the two-small high case with the bill.
-/
noncomputable section
namespace Reservations.Bands.Schedules
open Finset TSPGap RecursiveTSP
open Exterior.Controls.Region
open scoped Classical
set_option maxHeartbeats 2000000
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    (H : Schedules d hx)

/-- **The removed regions' leftover at the regional bill.** As `removedPhi_le`, without the
coarsening `phiBill_le_double`. -/
theorem removedPhi_le_bill (hc : IsMetric c) :
    ∑ R : Region d, H.removedPhi R ≤
      (Column.chi:ℝ)*∑ U ∈ Grid.members c ∩ H.removals,
        Grid.arrival hc d.u U*phiBill (Grid.excess x U) := by
  classical
  set A := (univ : Finset (Region d)).filter fun R => R.P ∈ H.removals ∧ R.P ≠ univ
  have hchi : (0:ℝ) ≤ (Column.chi:ℝ) := by norm_num [Column.chi,Column.mu,Column.rho]
  have hsplit : ∑ R : Region d, H.removedPhi R =
      ∑ R ∈ A, R.price*phiBill (Grid.excess x R.P) := by
    rw [sum_filter]
    refine sum_congr rfl fun R _ => ?_
    unfold removedPhi
    by_cases hu : R.P = univ
    · have h0 : Grid.excess x R.P = 0 := by rw [Grid.excess,ite_eq_left hu]
      have hz : phiBill (Grid.excess x univ) = 0 := by rw [← hu,h0,phiBill_at_zero]
      simp only [hu,or_true,ite_true,ne_eq,not_true_eq_false,and_false,ite_false]
      rw [hz,mul_zero]
    · by_cases hr : R.P ∈ H.removals
      · simp [hr,hu]
      · simp [hr,hu]
  rw [hsplit]
  have hterm : ∀ R ∈ A, R.price*phiBill (Grid.excess x R.P) ≤
      (Column.chi:ℝ)*(Grid.arrival hc d.u R.P*phiBill (Grid.excess x R.P)) := by
    intro R hR
    obtain ⟨-,hu⟩ := (mem_filter.mp hR).2
    obtain ⟨hm,_⟩ := Grid.region_birth hc R hu
    have h0 := Grid.excess_nn hx hm
    have hp := region_price_le hc R hu
    have hbn := bill_nn h0
    have hpos : 0 ≤ R.price := (d.positive _).le
    calc R.price*phiBill (Grid.excess x R.P)
        ≤ ((Column.chi:ℝ)*Grid.arrival hc d.u R.P)*phiBill (Grid.excess x R.P) :=
          mul_le_mul_of_nonneg_right hp hbn
      _ = _ := by ring
  refine (sum_le_sum hterm).trans ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hchi
  rw [← sum_image (f := fun U => Grid.arrival hc d.u U*phiBill (Grid.excess x U))
    (fun R _ R' _ h => Region.P_injective h)]
  apply sum_le_sum_of_subset_of_nonneg
  · intro U hU
    obtain ⟨R,hR,rfl⟩ := mem_image.mp hU
    obtain ⟨hr,hu⟩ := (mem_filter.mp hR).2
    exact mem_inter.mpr ⟨(Grid.region_birth hc R hu).1,hr⟩
  · intro U hU _
    have hm := (mem_inter.mp hU).1
    have h0 := Grid.excess_nn hx hm
    exact mul_nonneg (Grid.prices_nn hc (Grid.shift_ok d) hm).1 (bill_nn h0)

end Reservations.Bands.Schedules

namespace Reservations.Exterior.Controls.Region

/-- Up to `y` the bill is at most `φ₀ e`. -/
theorem phiBill_small_le {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ (Column.y:ℝ)) : phiBill e ≤ φ*e := by
  have hs0 : 0 ≤ s0 := by norm_num [s0,φ]
  unfold phiBill
  split_ifs with ha
  · unfold earlyPrice
    have : 0 ≤ s0*min e (Column.y0:ℝ) := mul_nonneg hs0 (le_min h0 (by norm_num [Column.y0]))
    linarith
  · exact le_rfl

/-- `B_{r_H}(e) ≤ B_{r_H}(1) e` on `[y,1]`: the ratio `B_{r_H}(e)/e` increases to one. -/
theorem regionPrice_rH_le {e : ℝ} (hy : (Column.y:ℝ) ≤ e) (h1 : e ≤ 1) :
    Exterior.Score.regionPrice (Column.rH:ℝ) e φ ≤
      Exterior.Score.regionPrice (Column.rH:ℝ) 1 φ * e := by
  have hy0 : (0:ℝ) ≤ (Column.y:ℝ) := by norm_num [Column.y]
  have h4 : 0 < 4 + e := by linarith
  have key : Exterior.Score.regionPrice (Column.rH:ℝ) e φ =
      (2+e) - (Column.rH:ℝ)*(2-e)*(2+(1-φ)*e)/(4+e) := by
    unfold Exterior.Score.regionPrice Exterior.Score.scale
    ring
  have key1 : Exterior.Score.regionPrice (Column.rH:ℝ) 1 φ = 3 - (Column.rH:ℝ)*(3-φ)/5 := by
    unfold Exterior.Score.regionPrice Exterior.Score.scale
    ring
  have hF : (2+e)*(4+e) - (Column.rH:ℝ)*(2-e)*(2+(1-φ)*e) ≤
      (3 - (Column.rH:ℝ)*(3-φ)/5)*e*(4+e) := by
    norm_num [Column.rH, Column.y, φ] at hy ⊢
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hy), sub_nonneg.2 h1]
  have hd : (2+e) - (3 - (Column.rH:ℝ)*(3-φ)/5)*e ≤
      (Column.rH:ℝ)*(2-e)*(2+(1-φ)*e)/(4+e) := by
    rw [le_div_iff₀ h4]
    linarith
  rw [key, key1]
  linarith

/-- Up to one the bill is at most `max(φ₀, B_{r_H}(1)) e`. -/
theorem phiBill_unit_le {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 1) :
    phiBill e ≤ max φ (Exterior.Score.regionPrice (Column.rH:ℝ) 1 φ) * e := by
  have hm := mul_le_mul_of_nonneg_right
    (le_max_left φ (Exterior.Score.regionPrice (Column.rH:ℝ) 1 φ)) h0
  have hm' := mul_le_mul_of_nonneg_right
    (le_max_right φ (Exterior.Score.regionPrice (Column.rH:ℝ) 1 φ)) h0
  by_cases hy : e ≤ (Column.y:ℝ)
  · exact (phiBill_small_le h0 hy).trans hm
  · have hy' : (Column.y:ℝ) ≤ e := le_of_lt (lt_of_not_ge hy)
    have hr := regionPrice_rH_le hy' h1
    have h02 : ¬ e ≤ 0.020 := by
      intro h
      have : (0.020:ℝ) < (Column.y:ℝ) := by norm_num [Column.y]
      exact hy (by linarith)
    unfold phiBill
    rw [ite_eq_right h02, ite_eq_right hy, ite_eq_left h1]
    exact max_le hm (hr.trans hm')

end Reservations.Exterior.Controls.Region

namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP Column Grid Bands.Schedules Laminar Reservations.Directed
open Exterior.Controls.Region
set_option maxHeartbeats 4000000

variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}

/-- The members' charge at the regional bill: `c_Qχ(phiBill e_U + phiBill e_V)`. -/
def memberBill (L : D.Schedules hx) (i : Fin L.m) : ℝ :=
  (cQ:ℝ)*(chi:ℝ)*(phiBill (Grid.excess x (L.U i)) + phiBill (Grid.excess x (L.V i)))

theorem removedPhi_sites_bill (hc : IsMetric c) (L : D.Schedules hx) :
    (cQ:ℝ)*∑ R : D.Region, L.removedPhi R ≤ atSites L (memberBill L) := by
  have h := L.removedPhi_le_bill hc
  rw [L.sum_removed hc (fun U => phiBill (Grid.excess x U))] at h
  have hcq : (0:ℝ) ≤ (cQ:ℝ) := by norm_num [cQ]
  calc (cQ:ℝ)*∑ R : D.Region, L.removedPhi R
      ≤ (cQ:ℝ)*((chi:ℝ)*∑ i, L.price i *
          (phiBill (Grid.excess x (L.U i)) + phiBill (Grid.excess x (L.V i)))) :=
        mul_le_mul_of_nonneg_left h hcq
    _ = atSites L (memberBill L) := by
        unfold atSites memberBill
        rw [mul_sum,mul_sum]
        refine sum_congr rfl fun i _ => ?_
        ring

/-- The bills are nonnegative (as `memberCharge_nonneg`). -/
theorem memberBill_nonneg (hc : IsMetric c) (L : D.Schedules hx) (i : Fin L.m) :
    0 ≤ memberBill L i := by
  have hcc : (0:ℝ) ≤ (cQ:ℝ)*(chi:ℝ) := by
    exact_mod_cast (by decide +kernel : (0:ℚ) ≤ cQ*chi)
  have hu := Grid.excess_nn hx (Grid.child_info hc _ (L.U_mem i)).1
  have hv := Grid.excess_nn hx (Grid.child_info hc _ (L.V_mem i)).1
  unfold memberBill
  exact mul_nonneg hcc (add_nonneg (bill_nn hu) (bill_nn hv))

/-- A member's excess as used by the charges is its cut excess, or zero for the whole set. -/
theorem sc_excess_cases (S : Finset (Fin (n+1))) :
    Grid.excess x S = 0 ∨ Grid.excess x S = cutSum x S - 2 := by
  unfold Grid.excess
  split_ifs
  · exact .inl rfl
  · exact .inr rfl

theorem memberBill_le_memberCharge (L : D.Schedules hx) (i : Fin L.m) :
    memberBill L i ≤ memberCharge L i := by
  obtain ⟨hl,hr⟩ := sc_cut L i
  have hU : 0 ≤ Grid.excess x (L.U i) := by
    rcases sc_excess_cases (x := x) (L.U i) with h | h
    · exact le_of_eq h.symm
    · rw [h]
      exact hl
  have hV : 0 ≤ Grid.excess x (L.V i) := by
    rcases sc_excess_cases (x := x) (L.V i) with h | h
    · exact le_of_eq h.symm
    · rw [h]
      exact hr
  have hcc : (0:ℝ) ≤ (cQ:ℝ)*(chi:ℝ) := by
    exact_mod_cast (by decide +kernel : (0:ℚ) ≤ cQ*chi)
  unfold memberBill memberCharge
  exact mul_le_mul_of_nonneg_left (add_le_add (phiBill_le_double hU) (phiBill_le_double hV)) hcc

/-- The bill of one member, bounded by a linear price in its cut excess. -/
theorem sc_bill_member (S : Finset (Fin (n+1))) {e k : ℝ} (he : e = cutSum x S - 2)
    (h0 : 0 ≤ e) (hk : 0 ≤ k) (hb : phiBill e ≤ k*e) : phiBill (Grid.excess x S) ≤ k*e := by
  rcases sc_excess_cases (x := x) S with h | h
  · rw [h, phiBill_at_zero]
    exact mul_nonneg hk h0
  · rw [h, ← he]
    exact hb

/-- **The draft's medium prices bound the bill**: `memberBill ≤ S_b j + S e`. -/
theorem memberBill_medium (L : D.Schedules hx) (i : Fin L.m) (hz : (L.trial i).z < (fH:ℝ)) :
    memberBill L i ≤ (scSb:ℝ)*smallEx L i + (scS:ℝ)*largeEx L i := by
  obtain ⟨hl,hr⟩ := sc_cut L i
  obtain ⟨hj1,he1⟩ := sc_eligible_medium L i hz
  have hφ : φ = ((Column.phi:ℚ):ℝ) := by norm_num [φ, Column.phi]
  have hB : Exterior.Score.regionPrice (Column.rH:ℝ) 1 φ = ((scBr rH 1 : ℚ):ℝ) := by
    unfold Exterior.Score.regionPrice Exterior.Score.scale scBr
    rw [hφ]
    push_cast
    ring
  set M := max φ (Exterior.Score.regionPrice (Column.rH:ℝ) 1 φ) with hM
  have hM0 : φ ≤ M := le_max_left _ _
  have hφ0 : (0:ℝ) ≤ φ := by norm_num [φ]
  have hcc : (0:ℝ) ≤ (cQ:ℝ)*(chi:ℝ) := by
    exact_mod_cast (by decide +kernel : (0:ℚ) ≤ cQ*chi)
  have hSb : (cQ:ℝ)*(chi:ℝ)*φ = (scSb:ℝ) := by
    rw [hφ, scSb]
    push_cast
    ring
  have hS : (cQ:ℝ)*(chi:ℝ)*M ≤ (scS:ℝ) := by
    rw [hM, hB, hφ]
    exact_mod_cast (by decide +kernel : cQ*chi*max Column.phi (scBr rH 1) ≤ scS)
  -- the two members, in the order small then large
  have hsl : phiBill (Grid.excess x (L.U i)) + phiBill (Grid.excess x (L.V i)) ≤
      φ*smallEx L i + M*largeEx L i := by
    unfold smallEx at hj1
    unfold largeEx at he1
    unfold smallEx largeEx
    rcases le_total (L.trial i).left (L.trial i).right with h | h
    · rw [min_eq_left h, max_eq_right h]
      rw [min_eq_left h] at hj1
      rw [max_eq_right h] at he1
      have b1 := sc_bill_member (L.U i) (rfl : (L.trial i).left = _) hl hφ0
        (phiBill_small_le hl hj1)
      have b2 := sc_bill_member (L.V i) (rfl : (L.trial i).right = _) hr (hφ0.trans hM0)
        (phiBill_unit_le hr he1)
      linarith
    · rw [min_eq_right h, max_eq_left h]
      rw [min_eq_right h] at hj1
      rw [max_eq_left h] at he1
      have b1 := sc_bill_member (L.V i) (rfl : (L.trial i).right = _) hr hφ0
        (phiBill_small_le hr hj1)
      have b2 := sc_bill_member (L.U i) (rfl : (L.trial i).left = _) hl (hφ0.trans hM0)
        (phiBill_unit_le hl he1)
      linarith
  have hj0 : 0 ≤ smallEx L i := le_min hl hr
  have he0 : 0 ≤ largeEx L i := hl.trans (le_max_left _ _)
  have := mul_le_mul_of_nonneg_left hsl hcc
  have h2 := mul_le_mul_of_nonneg_right hS he0
  unfold memberBill
  nlinarith [hSb]

/-- **Medium site with the bill.** The site pays the members' bills and the tail. -/
theorem mediumBills_site (L : D.Schedules hx) (i : Fin L.m) (hz0 : (k0:ℝ) ≤ (L.trial i).z)
    (hz1 : (L.trial i).z < (fH:ℝ)) (data : MediumIncrementData L i) :
    siteCharge L (fun _ _ => 0) i + memberBill L i ≤ -((gamma:ℝ)*smallEx L i/2) := by
  have h := medium_site L i hz0 hz1 data
  have hb := memberBill_medium L i hz1
  unfold mediumPrice at h
  linarith

/-- **Two small members at a high site, with the bill.** -/
theorem twoSmallBills_site (L : D.Schedules hx) (i : Fin L.m) (hz0 : (fH:ℝ) ≤ (L.trial i).z)
    (hl : (L.trial i).left ≤ (y:ℝ)) (hr : (L.trial i).right ≤ (y:ℝ))
    (data : TwoSmallIncrementData L i) :
    siteCharge L (fun _ _ => 0) i + memberBill L i ≤ 0 := by
  have h := twoSmall_site L i hz0 hl hr data
  have hb := memberBill_le_memberCharge L i
  linarith

end Reservations.Assembly
