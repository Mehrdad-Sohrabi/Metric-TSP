import Reservations.CloudDensityContain
import Reservations.CloudDensityCapture

/-! # Taking the best cut separately in each block

The first price interval may use any solid subset. The higher interval
retains the previous full-circuit estimate and its terminal supplement. -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Search
open RecursiveTSP.Pricing Paths.Global
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J A : Finset (Piece n)} {U V : Piece n}
  {H T S : Labels q.final.card} {e : Label q.final.card}
namespace CutPool
variable (C : q.CutPool J)

def capacity :=
  (2*∑ e ∈ q.portion (induced q.F C.pool) J, Incidence.mass x q.U e) -
    2*(C.tree.card:ℝ) - C.surplus

theorem capacity_bound (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic) :
    C.benefit ≤ C.capacity := by
  unfold capacity
  linarith only [C.capture hx hq hj (show C.pool ⊆ C.pool from Subset.rfl)]

theorem capacity_mono (hx : x ∈ subtourLP n) (hs : C.pool ⊆ H) :
    C.capacity + 2*(C.tree.card:ℝ) ≤
      2*∑ e ∈ q.portion (induced q.F H) J, Incidence.mass x q.U e := by
  have h : (∑ e ∈ q.portion (induced q.F C.pool) J, Incidence.mass x q.U e) ≤
      ∑ e ∈ q.portion (induced q.F H) J, Incidence.mass x q.U e := by
    refine sum_le_sum_of_subset_of_nonneg (inter_subset_inter ?_ Subset.rfl) ?_
    · intro e he
      induction e using Sym2.ind with
      | _ i j =>
        obtain ⟨hf,hr⟩ := mem_filter.mp he
        change (edgeGraph C.pool).Reachable i j at hr
        exact mem_filter.mpr ⟨hf,hr.mono (edgeGraph_mono hs)⟩
    intro e _ _
    induction e using Sym2.ind
    exact pairSum_nonneg hx.1 _ _
  unfold capacity
  linarith only [h,C.surplus_nn hx]

theorem sub_circuit : C.pool ⊆ (q.circuit J).pool := by
  by_cases hj : q.relevant J
  · exact C.included hj
  rw [C.enabled hj]
  exact empty_subset _

end CutPool

def fullCut (q : Schedule R R.children) (J : Finset (Piece n)) : q.CutPool J :=
  let C := q.circuit J
  ⟨C.pool,C.tree,C.basis,C.enabled,C.sub,C.solid⟩

theorem has_best_cut (q : Schedule R R.children) (J : Finset (Piece n)) :
    ∃ B : q.CutPool J, ∀ C : q.CutPool J, C.capacity ≤ B.capacity := by
  have inj : Function.Injective (fun C : q.CutPool J => (C.pool,C.tree)) := by
    rintro ⟨p,t,_,_,_,_⟩ ⟨p',t',_,_,_,_⟩ h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    rfl
  let := Finite.of_injective _ inj
  let := Fintype.ofFinite (q.CutPool J)
  obtain ⟨B,_,hm⟩ := exists_max_image univ CutPool.capacity ⟨q.fullCut J,mem_univ _⟩
  exact ⟨B,fun C => hm C (mem_univ _)⟩

def bestCut (q : Schedule R R.children) (J : Finset (Piece n)) : q.CutPool J :=
  (q.has_best_cut J).choose

def peakCut (q : Schedule R R.children) (J : Finset (Piece n)) := (q.bestCut J).capacity

theorem CutPool.le_peak (C : q.CutPool J) : C.capacity ≤ q.peakCut J :=
  (q.has_best_cut J).choose_spec C

theorem net_le_peak (q : Schedule R R.children) (J : Finset (Piece n)) :
    q.netPressure J ≤ q.peakCut J := by
  refine le_trans ?_ (q.fullCut J).le_peak
  rw [netPressure,exposedPressure,add_sub_cancel_right]
  exact le_rfl

def cutCredit (q : Schedule R R.children) (J : Finset (Piece n)) :=
  max (q.pressureCredit J) ((Paths.Price.w₀:ℝ)*(q.peakCut J + q.overcharge J))

theorem pressure_le_credit (q : Schedule R R.children) (J : Finset (Piece n)) :
    q.pressureCredit J ≤ q.cutCredit J := le_max_left _ _

theorem CutPool.credit (C : q.CutPool J) (hx : x ∈ subtourLP n)
    (hq : q.Full) (hj : J ∈ q.cyclic) :
    (Paths.Price.w₀:ℝ)*(C.benefit + q.overcharge J) ≤ q.cutCredit J :=
  le_trans (mul_le_mul_of_nonneg_left (add_le_add
    ((C.capacity_bound hx hq hj).trans C.le_peak) le_rfl) weight_limits.1) (le_max_right _ _)

theorem cut_credit_layers (q : Schedule R R.children) (J : Finset (Piece n)) :
    q.cutCredit J ≤
      (Paths.Price.w₀:ℝ)*max (q.peakCut J) 0 +
      (wi-Paths.Price.w₀)*max (q.netPressure J - q.endFee J) 0 +
      wi*q.overcharge J := by
  obtain ⟨h₀,h₁,_⟩ := weight_limits
  refine max_le ((q.credit_layers J).trans ?_) ?_
  · exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left
      (max_le_max (q.net_le_peak J) le_rfl) h₀) le_rfl) le_rfl
  have ho : 0 ≤ q.overcharge J := sum_nonneg fun _ _ => q.extra_nn _
  linarith only [mul_le_mul_of_nonneg_left (le_max_left (q.peakCut J) 0) h₀,
    mul_nonneg (sub_nonneg.mpr h₁) (le_max_right (q.netPressure J-q.endFee J) 0),
    mul_le_mul_of_nonneg_right h₁ ho]

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.cut_credit_layers
