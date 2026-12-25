import Reservations.PathAdvanceClip
import Reservations.PathStoppedLinks
import Reservations.PathBlockCount

/-!
# §6.4. The reserve above the base premium

A rate above ρ requires a positive tracking charge on every interval label.
With no such charges, the full final B′ of the integrated component
deficit remains available. The general inequality deducts only the part
of each actual tree rate above the chosen cut.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.PriceRun
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Paths.Polygon.Problem Paths.Search Paths.Graphic Paths.Global
set_option maxHeartbeats 3800000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  {q : Schedule R R.children} {S : q.PriceSeed} {B : q.BlockTrees} (P : PriceRun S B)

def rankSaving :=
  paperStop*(2*q.steps.card + q.D/2 - q.bridgeCredit) +
    (∑ e ∈ q.F \ B.prescribed, Incidence.mass x q.U e * P.layers.connection e) -
    ((∑ e ∈ P.tree \ B.prescribed, S.book.rate B.prescribed paperStop e) +
      paperStop*q.attachmentCount)

theorem rankSaving_nn (hx : x ∈ subtourLP n) : 0 ≤ P.rankSaving :=
  sub_nonneg.mpr (P.search_cost hx)

theorem rank_floor (hx : x ∈ subtourLP n) :
    paperStop*(2*q.steps.card + q.D/2 - q.bridgeCredit) -
      ((∑ e ∈ P.tree \ B.prescribed, S.book.rate B.prescribed paperStop e) +
        paperStop*q.attachmentCount) ≤ P.rankSaving := by
  unfold rankSaving
  refine sub_le_sub (le_add_of_nonneg_right (sum_nonneg fun e _ =>
    mul_nonneg ?_ (P.layers.range _).1)) le_rfl
  induction e using Sym2.ind
  exact pairSum_nonneg hx.1 _ _

def tailCost (u : ℝ) :=
  ∑ e ∈ P.tree \ B.prescribed, max (S.book.rate B.prescribed paperStop e - u) 0

theorem rank_tail (hx : x ∈ subtourLP n) {u : ℝ} (hu : 0 ≤ u) (hs : u < paperStop) :
    (paperStop-u)*(q.D/2 - q.bridgeCredit - q.creation) - P.tailCost u ≤ P.rankSaving := by
  have hb : q.deficient ⊆ B.prescribed := (filter_subset _ _).trans subset_union_right
  have hh := B.prescribed_supported.trans q.prescribed_sub
  have h₀ : ∀ e ∈ B.prescribed, S.book.rate B.prescribed paperStop e = 0 :=
    fun _ he => ite_eq_left he
  have h := P.layers.clipped_cost hu hs hx (card_pos.mpr q.final_nonempty) q.U
    (fun i => (R.mem_children.mp (q.final_sub (q.U_mem i))).1.nonempty)
    (fun i j h => R.children_disjoint (q.final_sub (q.U_mem i)) (q.final_sub (q.U_mem j))
      (fun h' => h (q.U_inj h'))) (hb.trans hh) (fun _ h => h₀ _ (hb h))
    (fun _ he => (mem_filter.mp (mem_filter.mp he).1).2.1) P.search
  have hq : (∑ i, Incidence.missing x q.U q.F i) = ∑ V ∈ q.final, q.loss V := by
    simp_rw [q.missing_eq]
    exact q.reindex q.loss
  rw [hq,← q.pieces_card,q.piece_count] at h
  have free : (∑ e ∈ B.prescribed, Incidence.mass x q.U e * P.layers.connection e) = 0 := by
    refine sum_eq_zero fun e he => ?_
    rw [le_antisymm ((P.layers.bound (hh he)).trans_eq (h₀ _ he)) (P.layers.range _).1,mul_zero]
  have given : (∑ e ∈ B.prescribed, min (S.book.rate B.prescribed paperStop e) u) = 0 :=
    sum_eq_zero fun e he => by rw [h₀ e he,min_eq_left hu]
  have late : (∑ e ∈ P.tree \ B.prescribed, S.book.rate B.prescribed paperStop e) =
      (∑ e ∈ P.tree, min (S.book.rate B.prescribed paperStop e) u) + P.tailCost u := by
    rw [← sum_sdiff P.contains (f := fun e => min (S.book.rate B.prescribed paperStop e) u),
      given,add_zero,tailCost,← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    rcases le_total (S.book.rate B.prescribed paperStop e) u with le|ge
    · rw [min_eq_left le,max_eq_right (sub_nonpos.mpr le),add_zero]
    rw [min_eq_right ge,max_eq_left (sub_nonneg.mpr ge),add_sub_cancel]
  rw [rankSaving,late,sum_sdiff_eq_sub hh,free,attachmentCount,D,← q.credit_eq,prescribedDeficit,
    creation]
  linarith only [h]

theorem rank_premium (hx : x ∈ subtourLP n) :
    Bprime*(q.D/2 - q.bridgeCredit - q.creation) - P.tailCost ρ ≤ P.rankSaving := by
  have hp : ρ < paperStop := by
    apply lt_add_of_pos_right
    unfold Bprime
    exact_mod_cast (by decide +kernel : (0:ℚ) < Column.chi*Column.B)
  simpa only [paperStop,add_sub_cancel_left] using P.rank_tail hx rho_nn hp

theorem rank_no_tracking (hx : x ∈ subtourLP n)
    (free : ∀ e ∈ q.F, ∃ b ∈ Paths.Search.labels q.U e, c b < R.price*μ ∧ S.tracking b = 0) :
    Bprime*(q.D/2 - q.bridgeCredit - q.creation) ≤ P.rankSaving := by
  have none : P.tailCost ρ = 0 := by
    refine sum_eq_zero fun e he => max_eq_right (sub_nonpos.mpr ?_)
    have hf := P.search.sub (mem_sdiff.mp he).1
    obtain ⟨b,hb,hc,hb'⟩ := free _ hf
    refine (S.book.rate_bound B.prescribed paperStop hf hb).trans ?_
    have nn := S.book.range _ hf b hb
    have hz : S.book.u b = 0 := by
      change max 0 (c b/R.price-μ) + S.tracking b = 0
      rw [hb',add_zero]
      apply max_eq_left
      apply sub_nonpos.mpr
      exact (div_le_iff₀ (show 0 < R.price from d.positive _)).mpr (hc.le.trans_eq (mul_comm _ _))
    rw [Book.raw,hz]
    split
    · rw [add_zero]
      exact (mul_le_of_le_one_left nn.1 (sub_le_self _ eta_nn)).trans nn.2.1
    exact (add_zero _).trans_le nn.2.1
  simpa only [none,sub_zero] using P.rank_premium hx

end Reservations.Bands.Region.Schedule.PriceRun
#print axioms Reservations.Bands.Region.Schedule.PriceRun.rank_premium
#print axioms Reservations.Bands.Region.Schedule.PriceRun.rank_no_tracking
