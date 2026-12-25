import Reservations.CloudEndBonusFibers
import Reservations.PathBlocks
import Reservations.Paths

/-! # A pair of terminal leaves and the exact two-rate ledger -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open Classical Finset Residual SimpleGraph RecursiveTSP.Price.Exposure
set_option maxHeartbeats 3000000
variable {α : Type*} [DecidableEq α]

/-- A vertex with exactly two usable neighbors cannot reach a third
vertex when both neighbors are forced to be leaves. Only the first
two edges of the path are needed. -/
theorem bonus_leaf_pair {G H T : SimpleGraph α} {J : Finset α} {U V W Z : α}
    (deg : (usable G J U).card = 2)
    (uw : W ∈ usable G J U) (uv : V ∈ usable G J U)
    (zu : Z ∈ J.erase U) (zw : Z ≠ W) (zv : Z ≠ V)
    (reach : (remaining T J).Reachable Z U)
    (first : ∀ X, T.Adj U X → (remaining T (J.erase U)).Reachable Z X →
      H.Adj U X ∧ X ∈ usable G J U)
    (second : ∀ X, X = W ∨ X = V → H.Adj U X →
      ∀ Y ∈ J, T.Adj X Y → (remaining T (J.erase X)).Reachable Z Y → Y = U) :
    W = V := by
  by_contra ne
  have pair : usable G J U = {W,V} := by
    refine (eq_of_subset_of_card_le (insert_subset uw (singleton_subset_iff.mpr uv)) ?_).symm
    rw [deg,card_pair ne]
  obtain ⟨X,_,ux,r⟩ := neighbor_of_reachable T J zu reach
  obtain ⟨edge,xu⟩ := first X ux r
  rw [pair,mem_insert,mem_singleton] at xu
  have zx : Z ≠ X := fun h => xu.elim (fun e => zw (h.trans e)) (fun e => zv (h.trans e))
  obtain ⟨Y,hy,xy,ry⟩ := neighbor_of_reachable T (J.erase U) (mem_erase.mpr ⟨zx,zu⟩) r
  obtain ⟨ny,yj⟩ := mem_erase.mp (mem_erase.mp hy).2
  exact ny (second X xu edge Y yj xy
    (ry.mono (remaining_mono _ (erase_subset_erase _ (erase_subset _ _)))))

theorem bonus_account {E K : Finset α} {h loss ex : α → ℝ} {cost rev : ℝ}
    (sub : K ⊆ E)
    (balance : (∑ W ∈ E, loss W) + rev + (∑ W ∈ K, loss W) ≤ 2*cost)
    (high : 0.065*(∑ W ∈ K, h W) ≤ ∑ W ∈ K, 0.056*(2*loss W + ex W))
    (low : 0.038*(∑ W ∈ E \ K, h W) ≤ ∑ W ∈ E \ K, 0.131*(2*loss W + ex W)/4)
    (cap : ∀ W ∈ E, h W ≤ Column.ell)
    (nn : ∀ W ∈ E, 0 ≤ ex W)
    (first : 0 ≤ ∑ W ∈ K, loss W) (hr : 0 ≤ rev) (hc : 0 ≤ cost) :
    0.065*(∑ W ∈ E, h W) + 0.2*(Paths.Price.bp:ℝ)*rev ≤
      (Paths.Price.qE:ℝ)*cost + 0.08*(∑ W ∈ E, ex W) + 0.00955*((E \ K).card:ℝ) := by
  rw [←mul_sum,sum_add_distrib,←mul_sum] at high
  rw [←sum_div,←mul_sum,sum_add_distrib,←mul_sum] at low
  have lim := sum_le_sum (s:=E \ K) fun W hw => cap W (mem_sdiff.mp hw).1
  rw [sum_const,nsmul_eq_mul] at lim
  have rates : (0.131:ℝ) ≤ Paths.Price.qE ∧ 0.2*(Paths.Price.bp:ℝ) ≤ 0.0655 := by
    norm_num [Paths.Price.qE,Paths.Price.τ,Column.cQ,Column.zeta,Column.mu,Column.rho,
      Column.v,Column.B,Column.h,Column.fH,Column.theta,Column.R,Column.f,Paths.Price.bp,Paths.Price.eps]
  have highEx := sum_nonneg (s:=K) (fun W hw => nn W (sub hw))
  have lowEx := sum_nonneg (s:=E \ K) (fun W hw => nn W (mem_sdiff.mp hw).1)
  have bound : (∑ W ∈ E \ K, h W) ≤ ((E \ K).card:ℝ)*0.292 :=
    lim.trans (mul_le_mul_of_nonneg_left (by norm_num [Column.ell]) (Nat.cast_nonneg _))
  rw [←sum_sdiff sub (f:=loss)] at balance
  rw [←sum_sdiff sub (f:=h),←sum_sdiff sub (f:=ex)]
  linarith only [high,low,balance,bound,first,highEx,lowEx,
    mul_le_mul_of_nonneg_right rates.1 hc,mul_le_mul_of_nonneg_right rates.2 hr,
    Nat.cast_nonneg (α:=ℝ) (E \ K).card]

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.bonus_leaf_pair
#print axioms Reservations.Bands.Region.Schedule.bonus_account
