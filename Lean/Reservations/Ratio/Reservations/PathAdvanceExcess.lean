import Reservations.PathAdvanceWitness
import Reservations.Allocation
import Reservations.Branches

/-!
# §6. A sufficient condition using the charge on the nonroot cells

If cell charges total at most 1.48 times the root charges, the root
part of the available price covers the entire merge gap. This leaves
the other resources for the prescribed forest. The site condition is
automatic for a schedule with no pair removals.
-/
noncomputable section
namespace Reservations.Paths.Global
open TSPGap Finset Classical RecursiveTSP Column Bands.Schedules Grid
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {D : Bands c x} {hx : x ∈ subtourLP n}
  {L : D.Schedules hx} {tree K : Labels n}

theorem bridge_part (L : D.Schedules hx) : L.bridgeCredit ≤ L.missing/2 := by
  rw [Bands.Schedules.bridgeCredit,Bands.Schedules.missing,sum_div]
  refine sum_le_sum fun R _ => ?_
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (D.positive R.level).le
  exact le_trans (le_add_of_nonneg_right
    (sum_nonneg (fun _ _ => Nat.cast_nonneg _))) ((L.localPlan R).bridgeCredit_bound hx)

theorem gap_under_roots (hn : 3 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1)
    (ht : IsKruskal (-c) K) (hx : x ∈ subtourLP n) (r : Fin n)
    (small : chargeTotal hc D.u (cells c x) ≤ 1.48*chargeTotal hc D.u (roots c r)) :
    mergeGap c x K D.u ≤ (v:ℝ)*wi*chargeTotal hc D.u (roots c r) := by
  have h₁ : 0 ≤ (1-(chi:ℝ))/2 := by norm_num [chi,mu,rho]
  have h₂ : (1-(chi:ℝ))/2*(1.48+1) ≤ (v:ℝ)*wi := by
    norm_num [chi,mu,rho,v,zeta,wi,Price.wi,k,sig,f]
  rw [gap_exact hn hc hx unit ht r]
  exact le_trans (mul_le_mul_of_nonneg_left (add_le_add small le_rfl) h₁)
    (by linarith only [mul_le_mul_of_nonneg_right h₂ (fees_nn hc (shift_ok D) r)])

theorem witness_baseline (hn : 3 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1)
    (ht : IsKruskal (-c) K) (C : Contacts L) (W : Realized L tree) (r : Fin n)
    {room required mid : ℝ}
    (small : chargeTotal hc D.u (cells c x) ≤ 1.48*chargeTotal hc D.u (roots c r))
    (paid : payments W ≤ ((rho:ℝ)+B)*Nsites L + ((B:ℝ)-Bprime)*C.total)
    (enough : required + wi*chargeTotal hc D.u (roots c r) ≤ room + ordinaryPay L)
    (hm : 0 ≤ mid) : 3/2 ≤ witnessPrice room C K W required mid := by
  have qcn : 0 ≤ L.QC :=
    sum_nonneg fun R _ => mul_nonneg (D.positive R.level).le
      (sum_nonneg fun _ hu => (L.localPlan R).loss_nn hx
        (mem_filter.mp (mem_filter.mp (mem_filter.mp hu).1).1).1)
  have bh : 0 ≤ (B:ℝ)/h := div_nonneg b_pos.le Search.threshold_pos.le
  have bp : 0 ≤ Bprime := by norm_num [Bprime,chi,B,mu,f,zeta,rho]
  have op : 0 ≤ 1/(h:ℝ)-1 := by norm_num [h,fH,theta]
  have overpay : 0 ≤ overprice c x D.u :=
    sum_nonneg fun e _ => mul_nonneg (le_max_left _ _) (hx.1 e)
  have qr := L.path_nonneg
  have hr : 0 ≤ (rho:ℝ) := by norm_num [rho]
  have loss := mul_nonneg hr (add_nonneg (add_nonneg qr.1 qcn) qr.2.2.2.2.1)
  unfold witnessPrice ideal
  linarith only [paid,hm,loss,mul_nonneg bh qr.1,mul_nonneg op overpay,
    mul_le_mul_of_nonneg_left (bridge_part L) bp,
    mul_nonneg hr (qr.2.2.2.1.trans (bridge_part L)),
    gap_under_roots (D:=D) hn hc unit ht hx r small,
    mul_le_mul_of_nonneg_left enough v_pos.le]

theorem no_site_paid (C : Contacts L) (W : Realized L tree) (no : L.m = 0) :
    payments W ≤ ((rho:ℝ)+B)*Nsites L + ((B:ℝ)-Bprime)*C.total := by
  have empty : (univ : Finset (Fin L.m)) = ∅ := eq_empty_iff_forall_notMem.mpr
    fun i _ => by have := i.isLt; omega
  simp only [payments,Contacts.total,Nsites,atSites,empty,sum_empty,mul_zero,add_zero,le_refl]

theorem tree_under_witness (hn : 3 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1)
    (ht : IsKruskal (-c) K) (C : Contacts L) (W : Realized L tree) (r : Fin n)
    {room required mid : ℝ}
    (small : chargeTotal hc D.u (cells c x) ≤ 1.48*chargeTotal hc D.u (roots c r))
    (paid : payments W ≤ ((rho:ℝ)+B)*Nsites L + ((B:ℝ)-Bprime)*C.total)
    (enough : required + wi*chargeTotal hc D.u (roots c r) ≤ room + ordinaryPay L)
    (hm : 0 ≤ mid) :
    (∑ e ∈ K, c e) + lpCost c x / 2 ≤ witnessPrice room C K W required mid := by
  have mst : (∑ e ∈ K, c e) ≤ 1 := by
    rcases K.eq_empty_or_nonempty with empty|⟨e,he⟩
    · simp [empty]
    exact (le_add_of_nonneg_right (hc.nonneg e)).trans
      ((RecursiveTSP.Price.mst_edge_bound ht hc.nonneg hx he).trans_eq unit)
  exact le_trans (by linarith only [mst,unit])
    (witness_baseline hn hc unit ht C W r small paid enough hm)

end Reservations.Paths.Global
#print axioms Reservations.Paths.Global.gap_under_roots
#print axioms Reservations.Paths.Global.witness_baseline
#print axioms Reservations.Paths.Global.no_site_paid

#print axioms Reservations.Paths.Global.tree_under_witness
