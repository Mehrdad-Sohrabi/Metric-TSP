import Reservations.IncidentStars
import Reservations.CoverTree
import Reservations.PathTotals
import Reservations.PairSlopes

/-!
# Covering-tree costs after block deletion

Bridges and every attachment beyond two per pair are covered by the
missing-mass allowance. For an inactive cyclic block the rank of its
terminals pays for the remaining deficit. Surplus above one on the tree
and at least half of the block deficiency are retained as savings.
Active blocks are split exactly into prescriptions and completions.
-/
noncomputable section
namespace Reservations
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
set_option maxHeartbeats 2200000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region} {hx : x ∈ subtourLP n}
namespace Bands.Region.Schedule
open Residual
variable {q : Schedule R R.children} {J : Finset (Piece n)}

theorem cyclic_of_active (q : Schedule R R.children) (hj : J ∈ q.blocks.blocks)
    (ha : q.active J) : J ∈ q.cyclic := by
  obtain ⟨U,hU⟩ := ha
  obtain ⟨hu,ho⟩ := mem_inter.mp hU
  obtain ⟨hc,_,K,hk,hb,hk',_⟩ := mem_filter.mp ho
  have hm : K ∈ q.cyclic := mem_filter.mpr ⟨hk,hb⟩
  rwa [q.only_block hj hm hu hk' hc]

theorem inactive_terminals (q : Schedule R R.children) (h : ¬q.active J) :
    q.terminals J = J := by
  ext v
  rw [terminals,mem_sdiff]
  exact ⟨And.left,fun ha => ⟨ha,fun hb => h ⟨v,mem_inter.mpr ⟨ha,hb⟩⟩⟩⟩

namespace BlockTrees

variable (B : BlockTrees q)

def loss (J) := ∑ e ∈ B.tree J, (1-q.cap e)
def prescribedLoss (J) := ∑ e ∈ B.heavy J, (1-q.cap e)
def completionLoss (J) := ∑ e ∈ B.tree J \ B.heavy J, (1-q.cap e)
def rankCost (q : Schedule R R.children) (J : Finset (Piece n)) : ℝ := (((q.terminals J).card-2:ℕ):ℝ)
def adjustment (J : Finset (Piece n)) : ℝ :=
  if q.active J then
    B.prescribedLoss J + B.completionLoss J - rankCost q J - q.deficiency J
  else
    -(max (B.capTotal J-1) 0 + q.deficiency J/2)

theorem loss_card (hj : J ∈ q.blocks.blocks) :
    B.loss J = (J.card:ℝ) - 1 - B.capTotal J := by
  have he : ((B.tree J).card:ℝ) + 1 = J.card := by
    exact_mod_cast q.basis_card hj (B.best J hj).toForest
  rw [loss,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,capTotal,← he]
  ring

theorem loss_split (hj : J ∈ q.blocks.blocks) :
    B.loss J = B.prescribedLoss J + B.completionLoss J := by
  rw [loss,← sum_sdiff (B.best J hj).keeps,add_comm]
  rfl

theorem bridge_loss (hx : x ∈ subtourLP n) (hj : J ∈ q.blocks.blocks)
    (hn : ¬Biconnected R.graph J) : B.loss J ≤ q.deficiency J := by
  have hs := ((q.blocks.cases J hj).resolve_right hn).1
  have hi : ¬q.active J := fun ha => hn (mem_filter.mp (q.cyclic_of_active hj ha)).2
  have h := B.inactive_scaled hx hj hi
  rw [B.loss_card hj]
  norm_num only [hs,Nat.cast_ofNat] at h ⊢
  linarith only [h]

theorem cyclic_loss (hx : x ∈ subtourLP n) (hj : J ∈ q.cyclic) :
    B.loss J ≤ q.deficiency J + (rankCost q J + B.adjustment J) := by
  obtain ⟨hj,hb⟩ := mem_filter.mp hj
  rw [adjustment]
  split
  · rw [B.loss_split hj]
    exact le_of_eq (by ring)
  rename_i h
  rw [B.loss_card hj,rankCost,q.inactive_terminals h,Nat.cast_sub (by have := hb.size; omega),
    Nat.cast_ofNat]
  have hn : 0 ≤ q.deficiency J := le_max_right _ _
  rcases le_total (B.capTotal J) 1 with he|he
  · rw [max_eq_right (sub_nonpos.mpr he)]
    linarith only [B.inactive_half hx hj h hb.size]
  rw [max_eq_left (sub_nonneg.mpr he)]
  linarith only [hn]

theorem residual_loss (hx : x ∈ subtourLP n) :
    (∑ e ∈ B.all, (1-q.cap e)) ≤ (∑ J ∈ q.blocks.blocks, q.deficiency J) +
      (q.terminalRank + ∑ J ∈ q.cyclic, B.adjustment J) := by
  rw [all,sum_biUnion B.disjoint,terminalRank,← sum_add_distrib,cyclic,sum_filter,
    ← sum_add_distrib]
  refine sum_le_sum fun J hj => ?_
  split
  · rename_i hb
    exact B.cyclic_loss hx (mem_filter.mpr ⟨hj,hb⟩)
  rename_i hn
  rw [add_zero]
  exact B.bridge_loss hx hj hn

theorem regional (hx : x ∈ subtourLP n) :
    q.attachmentCount + (∑ e ∈ B.all, (1-q.cap e)) ≤
    2*q.steps.card + q.D/2 + q.terminalRank + (∑ J ∈ q.cyclic, B.adjustment J) := by
  rw [attachmentCount]
  linarith only [B.residual_loss hx,q.deficiency_budget hx]

end BlockTrees
end Bands.Region.Schedule

namespace Grid

variable {L : d.Schedules hx} {K : Labels n}

theorem site_reindex (L : d.Schedules hx) :
    Nsites L = ∑ R, R.price*((L.localPlan R).steps.card:ℝ) := by
  refine (L.by_region (fun R _ => R.price)).trans ?_
  exact sum_congr rfl fun R _ => by rw [sum_const,nsmul_eq_mul,mul_comm]

namespace TreeFamily

variable (A : TreeFamily L)

def cyclicAdjustment := ∑ R, R.price * ∑ J ∈ (L.localPlan R).cyclic, (A.block R).adjustment J

/-- No extra charge for a deficient bridge, a free link, or a removed
child. All remaining adjustments are internal to cyclic blocks. -/
theorem path_bound (hc : IsMetric c) (hK : IsKruskal (-c) K) :
    (A.links hc hK).path ≤ 2*Nsites L + L.missing/2 + L.termRank + A.cyclicAdjustment := by
  rw [A.link_path,site_reindex,Bands.Schedules.missing,Bands.Schedules.termRank,
    cyclicAdjustment,mul_sum,sum_div,← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun R _ => ?_
  refine (mul_le_mul_of_nonneg_left ((A.block R).regional hx) (d.positive R.level).le).trans_eq ?_
  unfold Bands.Region.price
  ring

end TreeFamily
end Grid
end Reservations

