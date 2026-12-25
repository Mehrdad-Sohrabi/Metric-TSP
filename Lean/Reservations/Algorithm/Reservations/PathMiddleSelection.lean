import Reservations.PathMiddlePrice

/-!
# Lemma 6.3, one common middle payment over all noncrossing lines

The stable sets are chosen to maximize each line score. The middle
surcharges of all lines use a single payment v(b/t) Z_mid when their
retained predecessor links lie in disjoint parts of the common ledger.
-/
noncomputable section
namespace Reservations.Paths.Polygon.Problem
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Pricing Grid
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable {n : ℕ} {c x : Vec n} {D : Bands c x} {hx : x ∈ subtourLP n}
  {S : D.Schedules hx} {K : Labels n} {a : CommonLinks S K}

structure PricedLine (a : CommonLinks S K) where
  P : Problem
  layout : Layout P
  line : Line layout n
  tags : Tags layout
  s : ℝ
  prices : Prices line tags.geometry s c x
  mids : Finset (Fin a.count)
  retained : ∀ i ∈ layout.middles, ∃ k ∈ mids, RetainedAt line tags s a i k

namespace PricedLine
variable (F : PricedLine a)

def start := F.s * ζ * ∑ i, F.tags.geometry.w i
def previous := F.s * ∑ i, F.tags.geometry.w i * (ρ - F.tags.geometry.pre i)
def softCost := F.s * ∑ e, F.tags.geometry.covered e
def chosenScore (A : Finset ℕ) := F.s * F.P.score A
def Maximizes (A : Finset ℕ) :=
  F.P.stable A ∧ ∀ B, F.P.stable B → F.P.score B ≤ F.P.score A

theorem select :
    ∃ A, F.Maximizes A ∧ F.start ≤ F.chosenScore A + F.previous + F.softCost +
      ((Column.v:ℝ)*Column.b/Column.t) * ∑ k ∈ F.mids, portionMargin a k := by
  obtain ⟨A,h,hmax,hs⟩ := F.tags.geometry.selection
  have hr : F.s * (∑ i, F.tags.geometry.reserve i) = F.previous +
      (∑ i ∈ F.layout.middles,
        F.s * α * F.tags.geometry.w i * (ρ - F.tags.geometry.pre i)) := by
    rw [previous,mul_sum,mul_sum,Layout.middles,sum_filter,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [Geometry.reserve]
    change F.s * ((if ∃ t, (F.layout.role t).middle = i then A₀ else 1) * _ * _) = _
    unfold A₀
    split <;> ring
  refine ⟨A,⟨h,hmax⟩,?_⟩
  unfold start chosenScore softCost
  linarith only [hr,mul_le_mul_of_nonneg_left hs F.prices.positive.le,
    middle_cost F.prices F.mids F.retained]

theorem simultaneous {ι : Type*} [Fintype ι] (G : ι → PricedLine a)
    (sub : ∀ i, (G i).mids ⊆ a.mid)
    (sep : Set.PairwiseDisjoint (Set.univ : Set ι) (fun i => (G i).mids)) :
    ∃ A : ι → Finset ℕ, (∀ i, (G i).Maximizes (A i)) ∧
      (∑ i, (G i).start) ≤
        (∑ i, (G i).chosenScore (A i)) + (∑ i, (G i).previous) +
        (∑ i, (G i).softCost) + (Column.v:ℝ) * Global.middle a := by
  choose A hA hp using fun i => (G i).select
  have h := sum_le_sum (s := univ) fun i _ => hp i
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum] at h
  have hd : (↑(univ : Finset ι) : Set ι).PairwiseDisjoint (fun i => (G i).mids) := by
    rwa [coe_univ]
  rw [← sum_biUnion hd] at h
  have hu : (univ.biUnion fun i => (G i).mids) ⊆ a.mid :=
    fun _ hk => by obtain ⟨i,_,hi⟩ := mem_biUnion.mp hk; exact sub i hi
  have he : ((Column.v:ℝ)*Column.b/Column.t) * (∑ k ∈ a.mid, portionMargin a k) =
      (Column.v:ℝ) * Global.middle a := by
    rw [Global.middle]
    change _ = (Column.v:ℝ) * ((Column.b:ℝ)/Column.t * ∑ k ∈ a.mid, portionMargin a k)
    ring
  have nn : 0 ≤ (Column.v:ℝ)*Column.b/Column.t := by
    have hv := (Rat.cast_nonneg (K := ℝ)).mpr (Price.triangle.1.trans Price.triangle.2.1)
    push_cast at hv
    exact hv
  refine ⟨A,hA,h.trans (add_le_add le_rfl ?_)⟩
  exact (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => portionMargin_nn a _)) nn).trans_eq he

end PricedLine
end Reservations.Paths.Polygon.Problem
#print axioms Reservations.Paths.Polygon.Problem.PricedLine.simultaneous
