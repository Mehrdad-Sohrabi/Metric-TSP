import Reservations.TightClaim

/-!
# The nonmixed exterior bill, including the root

In the small-excess range and from excess two onwards these bounds meet
the nonmixed prices directly. In the intermediate range we use the
fallback price, and keep the resulting charges explicit. The surcharge
is at most 2.01 times cQ per level containing a proper root region.
-/
noncomputable section
namespace Reservations.Grid
open TSPGap Finset Classical RecursiveTSP.Price Column
set_option maxHeartbeats 1800000
variable {n : ℕ} {c x : Vec n}

theorem sum_rootFee (hc : IsMetric c) (r : Fin n) (D : Bands c x) :
    (∑ P : D.Region, P.price * rootFee r P.P) ≤ chargeTotal hc D.u (roots c r) := by
  let S := univ.filter (fun P : D.Region => P.P ≠ univ)
  let f := fun U => birth hc D.u U * rootFee r U
  have hi : S.image Bands.Region.P ⊆ members c := by
    intro U hu
    obtain ⟨P,hp,rfl⟩ := mem_image.mp hu
    exact (region_birth hc P (mem_filter.mp hp).2).1
  have hn (U) : 0 ≤ rootFee r U := by unfold rootFee; split <;> norm_num
  calc
    _ = ∑ P ∈ S, P.price * rootFee r P.P := by
      symm
      refine sum_subset (subset_univ S) fun P _ h => ?_
      have he : P.P = univ := by simpa [S] using h
      simp [he,rootFee]
    _ = ∑ U ∈ S.image Bands.Region.P, f U := by
      rw [sum_image Bands.Region.P_injective.injOn]
      refine sum_congr rfl fun P h => ?_
      unfold f
      rw [(region_birth hc P (mem_filter.mp h).2).2]
    _ ≤ ∑ U ∈ members c, f U := sum_le_sum_of_subset_of_nonneg hi fun U h _ =>
      mul_nonneg (prices_nn hc (shift_ok D) h).2.1 (hn _)
    _ ≤ _ := by
      unfold roots
      rw [cell_sum hc D.u (rootFee r) (by simp [rootFee])]
      refine sum_le_sum fun U hu => mul_le_mul_of_nonneg_right ?_ (hn _)
      obtain ⟨_,_,pos,le⟩ := prices_nn hc (shift_ok D) hu
      change birth hc D.u U ≤ lifetime hc D.u U
      rw [← life_price hc (shift_ok D) hu]
      linarith

end Reservations.Grid

namespace Reservations.Bands.Schedules
open Finset TSPGap RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Exterior.Exchange Exterior.Trees Exterior.Trees.RegionList
open scoped Classical
set_option maxHeartbeats 1800000
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {R : Region d} {A B : Piece (n+1)} (H : Schedules d hx)

def awardByPrice (R : Region d) :=
  2*R.price/9 * (0.178*((H.localPlan R).componentFee -
    (cutPrice (Grid.excess x R.P) + 1.005*Grid.rootFee (Fin.last n) R.P)))

theorem root_adjusted (R : Region d) (h : Fin.last n ∈ R.P) :
    H.awardByPrice R ≤ 0 := by
  have hpay := H.component_le R
  have hs : 0 < R.price := d.positive _
  apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
  unfold Grid.excess Grid.rootFee cutPrice
  by_cases hu : R.P = univ
  · have h0 : cutSum x univ = 0 := by
      have hem : cutEdges (univ : Finset (Fin (n+1))) = ∅ := by
        ext e; induction e using Sym2.inductionOn with
        | _ u v => simp [mem_cutEdges_pair]
      simp [cutSum,hem]
    rw [hu,h0] at hpay
    simp [hu]
    linarith
  · rw [ite_eq_right hu,ite_eq_left (show Fin.last n ∈ R.P ∧ R.P ≠ univ from ⟨h,hu⟩)]
    split
    · linarith
    · rw [min_def]
      split <;> linarith

theorem adjusted_claim (μ : TreeDist n (internal x)) (hμ : IsMaxEntropyLimit μ)
    (R : Region d) :
    H.regionList.Claimable hx (le_refl (0:ℝ)) μ 0 R.P (H.awardByPrice R) := by
  have hs : 0 < R.price := d.positive _
  by_cases h : Fin.last n ∈ R.P
  · exact .inl (H.root_adjusted R h)
  have hp : R.P ≠ univ := fun he => h (he.symm ▸ mem_univ _)
  have eq : H.regionList.children R.P = (H.localPlan R).candidates := H.tested_eq R h
  have ee : H.awardByPrice R = H.regionList.tightAward R.P := by
    rw [awardByPrice,Grid.excess,ite_eq_right hp,Grid.rootFee,ite_eq_right (fun hv => h hv.1),
      mul_zero,add_zero,tightAward,fee,eq,H.region_price]
    rfl
  rw [ee]
  refine H.regionList.tight_claim hx R.P (node_region R) μ hμ (H.region_price R ▸ hs) ?_ ?_ ?_
  · change (Column.rho:ℝ) ≤ _
    norm_num [Column.rho]
  · rw [eq]
    exact fun U hu => le_trans (mem_filter.mp hu).2.2.1
      (by norm_num [Incidence.paperPolicy,Column.y])
  · exact sub_nonneg.mpr (hx.2.2 R.P R.upper.nonempty hp)

def cutBill (d : Bands c x) := ∑ R : Region d, R.price * cutPrice (Grid.excess x R.P)

def nonmixedBill (d : Bands c x) (hc : IsMetric c) :=
  cutBill d + 1.005*Grid.chargeTotal hc d.u (Grid.roots c (Fin.last n))

theorem nonmixed_tour (hn : 2 ≤ n) (hc : IsMetric c) :
    TourAt c (3/2 * lpCost c x - 2/9 * (0.178*(H.candidateFee - nonmixedBill d hc))) := by
  obtain ⟨μ,hμ,_⟩ := exterior_events hn hx
  have rows (P) (_ : P ∈ d.nodes) :
      H.regionList.Claimable hx (le_refl (0:ℝ)) μ 0 P (d.atNode H.awardByPrice P) := by
    by_cases h : ∃ R : Region d, R.P = P
    · obtain ⟨R,rfl⟩ := h
      rw [atNode_eq]
      exact H.adjusted_claim μ hμ R
    · exact .inl (by simp [atNode,h])
  have h := H.regionList.benchmark_tour hx (le_refl (0:ℝ)) hn hc le_rfl zero_le_one μ hμ
      (d.atNode H.awardByPrice) rows
  rw [atNode_sum] at h
  apply h.mono
  apply sub_le_sub_left
  have hr := mul_le_mul_of_nonneg_left (Grid.sum_rootFee hc (Fin.last n) d) (by norm_num : (0:ℝ) ≤ 1.005)
  have ht := sub_le_sub_left (add_le_add_right hr (cutBill d)) H.candidateFee
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 0.178))
    (by norm_num : (0:ℝ) ≤ 2/9)) ?_
  rw [candidateFee,cutBill,mul_sum,← sum_add_distrib,← sum_sub_distrib,mul_sum,mul_sum]
  exact sum_le_sum fun R _ => le_of_eq (by unfold awardByPrice; ring)

theorem nonmixed_column (hn : 2 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1) :
    (Column.cQ:ℝ)*H.candidateFee ≤ (Column.extCost:ℝ)*(3/2-tourOpt c) +
      (Column.cQ:ℝ)*nonmixedBill d hc := by
  have ht := tourOpt_le hc (H.nonmixed_tour hn hc)
  rw [unit] at ht
  have hcq : 0 ≤ (Column.cQ:ℝ) := by norm_num [Column.cQ]
  have hprice : (4500:ℝ)*(Column.cQ:ℝ) ≤ 178*(Column.extCost:ℝ) := by
    exact_mod_cast (by decide +kernel : (4500:ℚ)*Column.cQ ≤ 178*Column.extCost)
  linarith only [mul_le_mul_of_nonneg_left ht hcq,
    mul_le_mul_of_nonneg_right hprice (H.zero_claim hn hc unit)]

end Reservations.Bands.Schedules
