import Reservations.PathAdvanceBranchBill

/-!
# Smaller capped receipts for simultaneous direct-edge integration

A claimant costs at most .213 before its star receipts. Each distinct
pendant leaf supplies at most .205 and at most three quarters of its
ordinary bond.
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

def leafTicket (m : ℝ) := min 0.205 (0.75*m)

theorem leafTicket_nn {m : ℝ} (h : 0 ≤ m) : 0 ≤ leafTicket m :=
  le_min (by norm_num) (mul_nonneg (by norm_num) h)

theorem leafTicket_le {m : ℝ} (h : 0 ≤ m) : leafTicket m ≤ min 1 m := by
  unfold leafTicket
  exact min_le_min (by norm_num) (by linarith only [h])

theorem ticket_pair {d m : ℝ} (hm : 0 ≤ m) (hd : d ≤ max (Column.f:ℝ) m)
    (dd : d ≤ 2*(Column.f:ℝ)) :
    (1+Paths.Global.T)*d ≤ 0.213 + leafTicket m := by
  have f : 0 ≤ 0.25 + Paths.Global.T ∧
      (0.25+Paths.Global.T)*(2*(Column.f:ℝ)) ≤ 0.213 := by
    norm_num [Paths.Global.T,Paths.Price.T,Column.R,Column.B,Column.f,
      Column.zeta,Column.v,Column.rho,Column.mu]
  have r := missed_rates.1
  unfold untestedRate at r
  apply sub_le_iff_le_add'.mp
  refine le_min ?_ ?_
  · linarith only [mul_le_mul_of_nonneg_left dd tariff_values.2.1,r]
  rcases le_total m (Column.f:ℝ) with h|h
  · rw [max_eq_left h] at hd
    linarith only [mul_le_mul_of_nonneg_left hd tariff_values.2.1,r,hm]
  rw [max_eq_right h] at hd
  linarith only [hd,mul_le_mul_of_nonneg_left dd f.1,f.2]

namespace BranchBatch
variable (M : q.BranchBatch H T J)

def tickets (_ : q.BranchBatch H T J) (U : Piece n) :=
  ∑ W ∈ q.pendantSet H T J U, leafTicket (q.bond q.F U W)

theorem tickets_nn (hx : x ∈ subtourLP n) (U) : 0 ≤ M.tickets U :=
  sum_nonneg fun _ _ => leafTicket_nn (q.bond_nn hx ..)

theorem ticket_clip (hx : x ∈ subtourLP n) (U) :
    leafTicket (q.branchMass H T J U) ≤ M.tickets U := by
  rw [leafTicket,branchMass,mul_sum]
  exact MissBatch.clip_total (fun _ _ => mul_nonneg (by norm_num) (q.bond_nn hx ..)) (by norm_num)

theorem pair_ticket (hx : x ∈ subtourLP n) (hq : q.Full)
    {f : Label q.final.card} (ne : e ≠ f) (eq : M.fiber U = {e,f})
    (ok : ∀ i ∈ M.fiber U, q.branchEligible H T J U (M.tip i)) :
    M.rate U ≤ 0.213 + M.tickets U := by
  have he : e ∈ M.fiber U := by rw [eq];simp
  have hf : f ∈ M.fiber U := by rw [eq];simp
  have a := M.assigned he
  have b := M.assigned hf
  have bound : M.due U ≤ max (Column.f:ℝ) (q.branchMass H T J U) := by
    rw [M.fee_pair ne eq]
    linarith only [a.joint_faces b (ok e he) (ok f hf) hx hq ne,
      q.loss_nn hx (q.ordinary_final (mem_inter.mp a.owner).2)]
  have lim := M.rough hx hq U
  rw [eq,card_pair ne,Nat.cast_ofNat] at lim
  have h₀ : 0 ≤ q.branchMass H T J U := sum_nonneg fun _ _ => q.bond_nn hx ..
  exact (ticket_pair h₀ bound lim).trans (add_le_add le_rfl
    (M.ticket_clip hx U))

theorem owner_ticket (hx : x ∈ subtourLP n) (hq : q.Full) (hu : U ∈ M.owners) :
    M.rate U ≤ 0.209*((M.exceptional U).card:ℝ) +
      (if U ∈ M.claimants then 0.213 else 0) + M.tickets U := by
  have rough : M.rate U ≤ 0.209*((M.fiber U).card:ℝ) := by
    refine (mul_le_mul_of_nonneg_left (M.rough hx hq U) tariff_values.2.1).trans ?_
    rw [mul_left_comm,mul_comm ((M.fiber U).card:ℝ)]
    exact mul_le_mul_of_nonneg_right missed_rates.1 (Nat.cast_nonneg _)
  have nn := M.tickets_nn hx U
  by_cases paid : U ∈ M.claimants
  · rw [ite_eq_left paid]
    have zero := Nat.cast_nonneg (α:=ℝ) (M.exceptional U).card
    rcases M.split hu with ⟨e,he⟩|⟨e,f,ne,eq⟩
    · rw [he,card_singleton,Nat.cast_one] at rough
      linarith only [rough,nn,zero]
    by_cases some : ∀ i ∈ M.fiber U, q.branchEligible H T J U (M.tip i)
    · linarith only [M.pair_ticket hx hq ne eq some,zero]
    push Not at some
    obtain ⟨i,hi,hh⟩ := some
    have n₁ : (1:ℝ) ≤ ((M.exceptional U).card:ℝ) := by
      exact_mod_cast (show 1 ≤ (M.exceptional U).card from
        card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,hh⟩⟩)
    rw [eq,card_pair ne,Nat.cast_ofNat] at rough
    linarith only [rough,nn,n₁]
  have eq : M.exceptional U = M.fiber U := by
    refine Subset.antisymm (filter_subset _ _) fun e he => ?_
    exact mem_filter.mpr ⟨he,fun h => paid (mem_filter.mpr ⟨hu,e,he,h⟩)⟩
  rw [ite_eq_right paid,eq,add_zero]
  exact rough.trans (le_add_of_nonneg_right nn)


end BranchBatch
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.owner_ticket
