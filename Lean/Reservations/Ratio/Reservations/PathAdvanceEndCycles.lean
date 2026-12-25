import Reservations.PathAdvanceEndCases

/-!
# A stronger pressure estimate for a large cycle rank

Using the higher incidence weight permits the live-string term
to depend on spare terminals. This retains 0.0322 per cycle
after exceptional charges.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J I : Finset (Piece n)} {U V W X Y Z L P K D : Piece n}
  {H T : Labels q.final.card} {e : Label q.final.card}

theorem high_circuit_rate : HeavyDirections.IncidenceRate 0.207 0.104 ∧
    0.207 ≤ (Paths.Price.w₀:ℝ) ∧ (2*(Column.f:ℝ))*0.207 ≤ 0.0688 := by
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_⟩ <;>
    norm_num [Paths.Price.w₀,Column.k,Column.ded,qE,Paths.Price.qE,Paths.Price.τ,
      Column.cQ,Column.zeta,Column.mu,Column.rho,Column.v,Column.B,Column.h,Column.fH,
      Column.theta,Column.R,Column.f]

namespace BranchBatch
variable (M : q.BranchBatch H T J) (C : q.CycleSet J)

theorem high_local_incidence (hx : x ∈ subtourLP n) (hu : U ∈ C.interior) :
    0.207*(q.loss U + ((C.contactEnds U).card:ℝ)*q.loss U) ≤
      qE*q.loss U + (if U ∈ M.loose then q.loss U else 0) +
      0.104*((q.terminalPeers H J U).card:ℝ) := by
  have own := C.in_subset hu
  have hf := q.ordinary_final (mem_inter.mp own).2
  have hn := q.loss_nn hx hf
  have b := high_circuit_rate.1
  have hl : q.loss U ≤ (Column.theta:ℝ) := (mem_filter.mp (mem_inter.mp own).2).2.1
  have hb := q.ordinary_degree (mem_filter.mp M.path.rel.1).1
    (mem_inter.mp own).1 (mem_inter.mp own).2
  have he := (card_le_card (C.contactEnds_sub M.path.rel.1 U)).trans_eq hb
  have h₂ : ((C.contactEnds U).card:ℝ)*q.loss U ≤ 2*q.loss U :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast he) hn
  by_cases loose : U ∈ M.loose
  · rw [ite_eq_left loose]
    linarith only [mul_le_mul_of_nonneg_right b.free hn,h₂,
      Nat.cast_nonneg (α:=ℝ) (q.terminalPeers H J U).card]
  rw [ite_eq_right loose]
  rcases le_or_gt (C.contactEnds U).card 1 with one|two
  · have h₁ : ((C.contactEnds U).card:ℝ)*q.loss U ≤ 1*q.loss U :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast one) hn
    have hp : (1:ℝ) ≤ (q.terminalPeers H J U).card :=
      by exact_mod_cast M.peer_one C hu loose
    linarith only [h₁,hp,b.one,mul_le_mul_of_nonneg_left hl b.one_nn]
  have hp : (2:ℝ) ≤ (q.terminalPeers H J U).card := by
    exact_mod_cast (show 2 ≤ (q.terminalPeers H J U).card from
      Nat.le_trans two (card_le_card (M.retained_peers C hu loose)))
  have hh : 0 ≤ 3*(0.207:ℝ)-qE := by linarith only [b.one_nn]
  linarith only [h₂,hp,b.two,mul_le_mul_of_nonneg_left hl hh]

theorem high_all_incidence (C : q.CycleSet J) (hx : x ∈ subtourLP n) :
    0.207*(C.insideLoss + C.interiorFee) ≤ qE*q.hardLoss J + M.looseLoss +
      0.104*(((∑ U ∈ q.terminals J, q.valence H U):ℕ):ℝ) := by
  have h := sum_le_sum (s:=C.interior) fun _ hu => M.high_local_incidence C hx hu
  rw [← mul_sum,sum_add_distrib,C.interior_fee_sum,sum_add_distrib,sum_add_distrib,
    ← mul_sum,← mul_sum,← sum_filter] at h
  have hi : (∑ U ∈ C.interior, q.loss U) ≤ q.hardLoss J := by
    rw [q.hard_eq M.path.rel]
    exact sum_le_sum_of_subset_of_nonneg C.in_subset
      (fun U hu _ => q.loss_nn hx (q.ordinary_final (mem_inter.mp hu).2))
  have hl : (∑ U ∈ C.interior.filter (· ∈ M.loose), q.loss U) ≤ M.looseLoss :=
    sum_le_sum_of_subset_of_nonneg (fun U hu => (mem_filter.mp hu).2)
      (fun _ hu _ => q.loss_nn hx (q.ordinary_final (mem_inter.mp (M.loose_sub hu)).2))
  have hp : (∑ U ∈ C.interior, ((q.terminalPeers H J U).card:ℝ)) ≤
      (((∑ U ∈ q.terminals J, q.valence H U):ℕ):ℝ) := by
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr ((sum_le_sum_of_subset_of_nonneg C.in_subset
      (fun U _ _ => Nat.zero_le _)).trans M.path.peers)
  exact h.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hi qe_nonneg) hl)
    (mul_le_mul_of_nonneg_left hp (by norm_num)))

theorem high_cycle_pressure (hx : x ∈ subtourLP n) (hq : q.Full) :
    0.2412*(q.cycles J:ℝ) - 0.2768*((q.spare H J:ℝ)+(q.heavyClasses H J).card) ≤
      qE*q.hardLoss J + M.looseLoss + q.pressureCredit J := by
  let C := q.circuit J
  have hj := M.path.rel
  have b := M.path
  have pos := high_circuit_rate.1.weight_nn
  have credit := q.weight_le_credit J pos
    (high_circuit_rate.2.1.trans weight_limits.2.1)
  rw [max_eq_right (sub_nonpos.mpr high_circuit_rate.2.1),zero_mul,sub_zero] at credit
  have exposed := mul_le_mul_of_nonneg_left (exposure_inside hx hq hj.1) pos
  have live := mul_le_mul_of_nonneg_left (C.live_pressure hj b.first) pos
  have h := M.high_all_incidence C hx
  have price := mul_le_mul_of_nonneg_right high_circuit_rate.2.2
    (add_nonneg (Nat.cast_nonneg (α:=ℝ) (C.liveStrings H).card)
      (Nat.cast_nonneg (α:=ℝ) (q.cycles J)))
  have t := q.classes_bound hj.1 b.base (q.relevant_two hj)
  have u := q.unbroken_count hj b.base b.tree b.keeps
  have l := card_le_card (show C.liveStrings H ⊆ q.unbroken H J from filter_subset _ _)
  have count : ((C.liveStrings H).card:ℝ) + (q.isolates J).card +
      (q.heavyClasses H J).card ≤ (q.terminals J).card := by
    exact_mod_cast (show (C.liveStrings H).card + (q.isolates J).card +
      (q.heavyClasses H J).card ≤ (q.terminals J).card by omega)
  have total : (((∑ V ∈ q.terminals J, q.valence H V):ℕ):ℝ) + 2*((q.isolates J).card:ℝ) +
      2*((q.heavyClasses H J).card:ℝ) = 2*((q.terminals J).card:ℝ) + (q.cycles J:ℝ) := by
    exact_mod_cast b.terminal_count
  unfold spare
  push_cast
  unfold C at live h price count
  linarith only [credit,exposed,live,h,price,count,total]

end BranchBatch

namespace PriceRun
variable {S : q.PriceSeed} {B : q.BlockTrees} (P : PriceRun S B)
  (A : RegionalDirections B P.tree) (G : Edges n)
  (M : q.BranchBatch (B.heavy J) (q.portion P.tree J) J)

include M in
theorem high_cycle_net (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) :
    P.localGap A G J + B.completionCap J + 0.160*((q.isolates J).card:ℝ) +
      1.160*(q.spare (B.heavy J) J:ℝ) +
      1.204*(((q.heavyClasses (B.heavy J) J).card:ℝ)-1) +
      0.2412*(q.cycles J:ℝ) + q.directBudget J ≤
        (∑ U ∈ M.owners, M.rate U) + q.allMarks J +
          0.2768*((q.spare (B.heavy J) J:ℝ)+(q.heavyClasses (B.heavy J) J).card) := by
  have ht : 0 ≤ Paths.Global.T := by
    norm_num [Paths.Global.T,Paths.Price.T,Column.rho,Column.v,Column.zeta,Column.mu]
  linarith only [P.loose_net A G M hx hq hs hsat,M.high_cycle_pressure hx hq,
    q.bridgeCreditAt_nn hx M.path.rel.1,mul_nonneg ht (M.loose_nn hx)]


def highCycleTest (_ : PriceRun S B) (J : Finset (Piece n)) : Prop :=
  644*(q.cycles J:ℤ) + 5*(q.isolates J).card + 350 <
    1191*q.spare (B.heavy J) J + 20286*(q.heavyClasses (B.heavy J) J).card +
      1065*(q.lowCuts J).card

theorem high_cycle_test (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (hj : q.relevant J) (hp : 2 ≤ (q.isolates J).card)
    (pos : 0 < P.localGap A G J) : P.highCycleTest J := by
  have hb := (mem_filter.mp hj.1).1
  have b : q.BranchForest (B.heavy J) (q.portion P.tree J) J :=
    ⟨hj,P.order.priority hx hq _ hb,q.portion_forest A.tree hb,B.fixed_on A.extendsFixed hb⟩
  obtain ⟨N⟩ := b.has_batch

  have count : 4*(N.claimants.card:ℝ) + 6 ≤
      3*((q.terminals J).card:ℝ) + (q.lowCuts J).card := by
    have h := N.claim_split
    have m := q.relevant_two hj
    by_cases ne : (q.splitIsolates J).Nonempty
    · have := split_limit ne
      exact_mod_cast (show 4*N.claimants.card + 6 ≤
        3*(q.terminals J).card + (q.lowCuts J).card by omega)
    have hz := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp ne)
    exact_mod_cast (show 4*N.claimants.card + 6 ≤
      3*(q.terminals J).card + (q.lowCuts J).card by omega)
  have first := P.high_cycle_net A G N hx hq hs hsat
  have second := N.all_ticket_rates hx hq
  have hk := q.classes_positive hj.2.1 (B.heavy J)
  have k : (1:ℝ) ≤ ((q.heavyClasses (B.heavy J) J).card:ℝ) := by exact_mod_cast hk
  have ht := q.classes_bound hj.1 b.base (q.relevant_two hj)
  unfold highCycleTest
  apply (Int.cast_lt (R:=ℝ)).mp
  unfold spare at first second ⊢
  push_cast at first second ⊢
  rcases le_or_gt ((q.marked J).card + 2) (q.terminals J).card with sparse|dense
  · have third := N.ticket_forest hx hq sparse
    unfold spare at third
    push_cast at third
    linarith only [first,second,third,pos,count,k]
  have fee := fee_special hk hp
    (show (q.isolates J).card + 2*(q.heavyClasses (B.heavy J) J).card ≤ (q.terminals J).card
      by omega) (card_le_card (q.mark_terminal_base J))
  have extra : (specialFee (q.terminals J).card (q.marked J).card (q.isolates J).card:ℝ) +
      205*(((q.terminals J).card-(q.marked J).card:ℕ):ℝ) ≤ 302 := by
    exact_mod_cast (show specialFee (q.terminals J).card (q.marked J).card (q.isolates J).card +
      205*((q.terminals J).card-(q.marked J).card) ≤ 302 by unfold specialFee; split <;> omega)
  linarith only [first,second,N.dense_tickets hx hq,pos,count,k,fee,extra]

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.high_cycle_test
