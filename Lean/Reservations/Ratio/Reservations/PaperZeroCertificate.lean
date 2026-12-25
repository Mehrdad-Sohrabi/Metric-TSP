import Reservations.PaperZeroRows
import Reservations.TransferZeroSpecial

/-!
# Local tests remaining in the first allocation

The ordinary last row follows from the live mass bound. When the
capacity is raised to 17/8, one represented incidence of cost at
most 9/4 supplies the missing 3/8. The other local rows are only
required at triple rate strictly greater than 1/4.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Classical
open Cover.CycleTree (Represents)
set_option maxHeartbeats 1900000
set_option linter.unusedSectionVars false
variable {V I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k M : J} {r : J × Bool}
    (T : ZeroData Z) (reg : D.Regular) (hh : D.Distinct)
    [Fintype I] {l : I → V × V} (hg : Represents l D.raw univ)
    (ex : TopExclusion D) {raw : J → ℕ} {c : PathHall.Room J}

def Shared : Prop := ∀ j k,T.specialNode j → zeroOwner D k → j ≠ k →
    ¬ adj D j k → T.clash j k → T.burden {j,k} ≤ 3

def Positive : Prop := ∀ j,zeroOwner D j → incident D j → 1/4 < tripleRate D j →
    8 * tripleRate D j + T.scale j * T.room j + T.margin j ≤ 8

def Discount (Z : D.Family) := ∀ j,zeroOwner D j → incident D j → 1/8 < tripleRate D j →
    tripleRate D j ≤ 7/32 → nextE Z j → ∃ k r,boundary D k j r ∧ cost Z j k r ≤ 9/4

theorem margin_saving (d : T.scale j = 3) (cap : ∀ k r,cost Z j k r ≤ 3)
    (e : boundary D k j r) (save : cost Z j k r ≤ 9/4) : T.margin j ≤ -(3/8) := by
  have cut (k : J) (r : J × Bool) : T.correction j k r ≤ 0 :=
    T.correction_nonpos ((cap k r).trans_eq d.symm)
  have gain : T.correction j k r ≤ -(3/8) := by
    rw [correction,ite_eq_left e,d]
    have a : cost Z j k r - 3 ≤ -(3/4) := by linarith only [save]
    have b : (1:ℝ)/2 ≤ 1-T.room k := by linarith only [T.small k e.1]
    exact max_le (by linarith only [a]) ((mul_le_mul_of_nonneg_right a (by linarith only [b])).trans
      (by linarith only [b]))
  have g (k : J) (r : J × Bool) : 0 ≤ -T.correction j k r := neg_nonneg.mpr (cut _ _)
  have one : -T.correction j k r ≤ ∑ y,∑ t,-T.correction j y t :=
    (single_le_sum (fun t _ => g k t) (mem_univ r)).trans
      (single_le_sum (fun y _ => sum_nonneg fun t _ => g y t) (mem_univ k))
  simp only [sum_neg_distrib] at one
  unfold margin
  linarith only [one,gain]

include reg hh in
theorem chart_local (η : J → ℝ) (disc : Discount Z) (pos : (chart Z η).Positive) :
    (chart Z η).Local := by
  intro j z inc
  by_cases low : tripleRate D j ≤ 1/4
  swap
  · exact pos _ z inc (lt_of_not_ge low)
  obtain ⟨d,a⟩ := band_base Z η z low
  by_cases reward : 1/8 < tripleRate D j ∧ tripleRate D j ≤ 7/32 ∧ nextE Z j
  swap
  · apply (chart Z η).last_row (cap_three reg hh Z z) d
    rw [a]
    exact base_pay low reward
  obtain ⟨h,t,n⟩ := reward
  obtain ⟨k,r,e,save⟩ := disc j z inc h t n
  have g := (chart Z η).margin_saving d (cap_three reg hh Z z) e save
  have u : baseCap (tripleRate D j) (nextE Z j) = 17/8 := by
    simp only [baseCap,ne_of_gt (show 0 < tripleRate D j by linarith),not_le.mpr h,n,t,↓reduceIte]
  rw [d,a,u]
  linarith only [t,g]

include reg hh hg ex

theorem chart_small (η : J → ℝ) (G : Neighbor Z) (p : (chart Z η).Shared) :
    (chart Z η).Small where
  special _j z h := (chart Z η).special_burden reg hh hg ex (chart_ready _ _)
    (deficit_special _ _ z h)
  shared j k z y ne off h s := p j k (deficit_special _ _ z h) y ne off s
  tight _j _k z y e h := special_capacity η G ⟨z,y,e,h⟩

theorem chart_zero (G : Neighbor Z) (disc : Discount Z)
    (pos : (chart Z (fun _ => 0)).Positive) (p : (chart Z (fun _ => 0)).Shared) :
    ∃ T : ZeroData Z, T.Local ∧ T.Ready ∧ T.Edges ∧ T.Small :=
  ⟨chart Z (fun _ => 0),chart_local reg hh _ disc pos,chart_ready _ _,chart_edges hh _ G,
    chart_small reg hh hg ex _ G p⟩

theorem chart_test (η : J → ℝ) (G : Neighbor Z) (p : (chart Z η).Shared) :
    (chart Z η).Test :=
  (chart Z η).geometric reg hh hg ex (chart_ready _ _) (chart_edges hh η G)
    (chart_small reg hh hg ex η G p)

theorem chart_funded (η : J → ℝ) (G : Neighbor Z) (p : (chart Z η).Shared)
    (disc : Discount Z) (pos : (chart Z η).Positive)
    (pr : (chart Z η).PriceTest raw c) (path : PathHall.Fits (FixedShares.demand Z) c) :
    FixedShares.Funded Z raw :=
  (chart Z η).funded reg hh ex (chart_local reg hh η disc pos)
    (chart_test reg hh hg ex η G p) pr path

end Reservations.Selection.System.Transfer.ZeroData
#print axioms Reservations.Selection.System.Transfer.ZeroData.chart_funded
