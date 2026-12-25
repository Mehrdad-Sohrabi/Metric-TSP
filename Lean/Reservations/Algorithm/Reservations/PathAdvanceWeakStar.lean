import Reservations.PathAdvanceBranchMarked
import Reservations.PathAdvanceBranchCut

/-!
# An ordinary bond of .049 pays a claimant's excess

At a cut isolate take the best ordinary bond. A claimant can need
an extra .049 only when every such bond at its chosen cut is small.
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

def weakSplits (q : Schedule R R.children) (J : Finset (Piece n)) :=
  (q.splitIsolates J).filter fun W => ∀ U ∈ J ∩ q.ordinary, q.bond q.F U W < 0.049

def splitReceipt (q : Schedule R R.children) (J : Finset (Piece n))
    (p : Piece n → Piece n) (W : Piece n) :=
  if W ∈ q.weakSplits J then 0.049 else min 1 (q.bond q.F (p W) W)

theorem splitReceipt_nn (hx : x ∈ subtourLP n) (p : Piece n → Piece n) (W) :
    0 ≤ q.splitReceipt J p W :=
  ite_nonneg (by norm_num) (le_min zero_le_one (q.bond_nn hx ..))

theorem splitReceipt_ge (p : Piece n → Piece n)
    (top : ∀ W, ∀ U ∈ J ∩ q.ordinary, q.bond q.F U W ≤ q.bond q.F (p W) W)
    (hs : W ∈ q.splitIsolates J) : 0.049 ≤ q.splitReceipt J p W := by
  rw [splitReceipt]
  split
  · exact le_rfl
  refine le_min (by norm_num) ?_
  by_contra! low
  exact ‹W ∉ q.weakSplits J› (mem_filter.mpr ⟨hs,fun U hu => (top W U hu).trans_lt low⟩)

theorem split_duo_price {d m s : ℝ} (hd : d ≤ max (Column.f:ℝ) m)
    (dd : d ≤ 2*(Column.f:ℝ)) (hs : 0.049 ≤ s) (hm : min 1 m ≤ s) :
    (1+Paths.Global.T)*d ≤ 0.160 + s := by
  have f : 0 ≤ Paths.Global.T ∧ Paths.Global.T*(2*(Column.f:ℝ)) ≤ 0.160 := by
    norm_num [Paths.Global.T,Paths.Price.T,Column.R,Column.B,Column.f,
      Column.zeta,Column.v,Column.rho,Column.mu]
  have r := missed_rates.1
  unfold untestedRate at r
  rcases le_total m (Column.f:ℝ) with h|h
  · rw [max_eq_left h] at hd
    linarith only [mul_le_mul_of_nonneg_left hd tariff_values.2.1,r,hs]
  rw [max_eq_right h] at hd
  rcases le_total 1 m with h'|h'
  · rw [min_eq_left h'] at hm
    linarith only [mul_le_mul_of_nonneg_left dd tariff_values.2.1,r,hm]
  rw [min_eq_right h'] at hm
  linarith only [hd,mul_le_mul_of_nonneg_left dd f.1,f.2,hm]

namespace BranchBatch
variable (M : q.BranchBatch H T J)
  (p : Piece n → Piece n)

def splitStar (_ : q.BranchBatch H T J) (p : Piece n → Piece n) (U : Piece n) :=
  ∑ W ∈ q.pendantSet H T J U, q.splitReceipt J p W

variable (top : ∀ W, ∀ U ∈ J ∩ q.ordinary, q.bond q.F U W ≤ q.bond q.F (p W) W)
include top

theorem splitStar_ge (hx : x ∈ subtourLP n) (hu : U ∈ M.claimants) :
    0.049 ≤ M.splitStar p U := by
  obtain ⟨_,e,he,ok⟩ := mem_filter.mp hu
  obtain ⟨W,hw,uw⟩ := (M.assigned he).chord ok
  have hs := isolate_contact_cut M.path.rel.1 (M.assigned he).owner (q.pendantSet_sub hw)
    (q.neighbors_mem uw).2
  exact (splitReceipt_ge p top hs).trans
    (single_le_sum (f:=q.splitReceipt J p) (fun W _ => splitReceipt_nn hx p W) hw)

theorem mass_receipt (hx : x ∈ subtourLP n) (hu : U ∈ M.owners) :
    min 1 (q.branchMass H T J U) ≤ M.splitStar p U := by
  rw [branchMass]
  refine le_trans (MissBatch.clip_total (fun _ _ => q.bond_nn hx ..) zero_le_one) ?_
  refine sum_le_sum fun W _ => ?_
  rw [splitReceipt]
  split
  next h =>
    exact (min_le_right _ _).trans ((mem_filter.mp h).2 U (M.sub hu)).le
  exact min_le_min le_rfl (top W U (M.sub hu))

theorem pair_split_price (hx : x ∈ subtourLP n) (hq : q.Full)
    {f : Label q.final.card} (ne : e ≠ f) (eq : M.fiber U = {e,f})
    (ok : ∀ i ∈ M.fiber U, q.branchEligible H T J U (M.tip i))
    (hu : U ∈ M.claimants) : M.rate U ≤ 0.160 + M.splitStar p U := by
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

  exact split_duo_price bound lim (M.splitStar_ge p top hx hu)
    (M.mass_receipt p top hx (mem_filter.mp hu).1)

theorem owner_split_price (hx : x ∈ subtourLP n) (hq : q.Full) (hu : U ∈ M.owners) :
    M.rate U ≤ 0.209*((M.exceptional U).card:ℝ) +
      (if U ∈ M.claimants then 0.160 else 0) + M.splitStar p U := by
  have rough : M.rate U ≤ 0.209*((M.fiber U).card:ℝ) := by
    refine (mul_le_mul_of_nonneg_left (M.rough hx hq U) tariff_values.2.1).trans ?_
    rw [mul_left_comm,mul_comm ((M.fiber U).card:ℝ)]
    exact mul_le_mul_of_nonneg_right missed_rates.1 (Nat.cast_nonneg _)
  have nn : 0 ≤ M.splitStar p U := sum_nonneg fun W _ => splitReceipt_nn hx p W
  by_cases paid : U ∈ M.claimants
  · rw [ite_eq_left paid]
    have floor := M.splitStar_ge p top hx paid
    have zero := Nat.cast_nonneg (α:=ℝ) (M.exceptional U).card
    rcases M.split hu with ⟨e,he⟩|⟨e,f,ne,eq⟩
    · rw [he,card_singleton,Nat.cast_one] at rough
      linarith only [rough,floor,zero]
    by_cases some : ∀ i ∈ M.fiber U, q.branchEligible H T J U (M.tip i)
    · linarith only [M.pair_split_price p top hx hq ne eq some paid,zero]
    push Not at some
    obtain ⟨i,hi,hh⟩ := some
    have n₁ : (1:ℝ) ≤ ((M.exceptional U).card:ℝ) := by
      exact_mod_cast (show 1 ≤ (M.exceptional U).card from
        card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,hh⟩⟩)
    rw [eq,card_pair ne,Nat.cast_ofNat] at rough
    linarith only [rough,floor,n₁]
  have eq : M.exceptional U = M.fiber U := by
    refine Subset.antisymm (filter_subset _ _) fun e he => ?_
    exact mem_filter.mpr ⟨he,fun h => paid (mem_filter.mpr ⟨hu,e,he,h⟩)⟩
  rw [ite_eq_right paid,eq,add_zero]
  exact rough.trans (le_add_of_nonneg_right nn)

end BranchBatch
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.BranchBatch.owner_split_price
