import Reservations.SiteClassW

/-!
# The paper's premises for the anchors of both members

Draft lines 3897–3905 and 5226–5237. For a member `w` with partner `w'` the paper writes
`b_w = x(w, V ∖ (w ∪ w' ∪ C₀))`, so `b_U = b` and `b_W = b + D'`, where the members are oriented
so that `D' ≥ 0` (reversing them would improve the rate if `D' < 0`, line 3900). The cut
equations give the principal capacities

  `x(U, C₀) = 1 + z + e(U)`,   `x(W, C₀) = 1 + z + e(W) - D'`.

In Lean `b_W` is `outsideW` and `D'` is `orientGap = outsideW - b`. The second capacity is
`principal_massW_paper`, so `capacityW` is exactly the paper's bound, and the premise of
`AnchorClassW` (`e(W) + b - b_W ≤ 0.23`) is the paper's `e(W) - D' ≤ 0.23`. It follows from the
paper's `e(W) ≤ 0.23` and the orientation `D' ≥ 0` (`anchorClassW_of_paper`).

The paper's second case (line 5234: both excesses below `0.10`, threshold `1 - f_H - 0.063`)
also gives unique anchors for both members (`anchorU_unique_small`, `anchorW_unique_small`),
by `Column.anchor_small_excess`.
-/
noncomputable section
namespace Reservations.Bands.Schedules
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Pricing
set_option maxHeartbeats 2000000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n} (P : Schedules d hx)

/-- The paper's `D' = b_W - b` (Draft line 3898). -/
def orientGap (i : Fin P.m) : ℝ := P.outsideW (x := x) i - (P.step i).b x

/-- **The principal capacity of the partner** in the paper's form: the mass from `W` into the
principal component is `1 + z + e(W) - D'` (Draft line 3903). -/
theorem principal_massW_paper (i : Fin P.m) :
    ∑ e ∈ betweenEdges (P.step i).V (P.C i), x e =
      1 + (P.step i).rate x + (cutSum x (P.step i).V - 2) - P.orientGap (x := x) i := by
  rw [P.principal_massW i]
  unfold orientGap Region.Step.rate
  ring

/-- **`AnchorClassW` from the paper's premises**: rate at most `z₁`, the partner's excess at
most `0.23`, and the orientation `D' ≥ 0` (Draft line 3900). -/
theorem anchorClassW_of_paper {i : Fin P.m} (hr : (P.step i).rate x ≤ (Column.f:ℝ) + 0.0044)
    (he : cutSum x (P.step i).V - 2 ≤ 0.23) (ho : 0 ≤ P.orientGap (x := x) i) :
    P.AnchorClassW i := by
  refine ⟨hr,?_⟩
  unfold orientGap at ho
  linarith

theorem small_excess_num :
    (1:ℝ) + ((Column.f:ℝ) + 0.0044) + 0.10 < 2*(1 - (Column.fH:ℝ) - 0.063) := by
  obtain ⟨h1,h2⟩ := Column.anchor_small_excess
  have h1' : ((0.68:ℚ):ℝ) ≤ ((1 - Column.fH - 0.063 : ℚ) : ℝ) := by exact_mod_cast h1
  have h2' : (((1:ℚ) + (Column.f + 0.0044) + 0.10 : ℚ) : ℝ) < ((2*0.68 : ℚ) : ℝ) := by
    exact_mod_cast h2
  push_cast at h1' h2'
  linarith

/-- **The paper's second case for the tested member** (Draft line 5234): with excess at most
`0.10` and rate at most `z₁`, at most one contact carries interval mass `1 - f_H - 0.063`. -/
theorem anchorU_unique_small (hxlp : x ∈ subtourLP n) {i : Fin P.m}
    (hr : (P.step i).rate x ≤ (Column.f:ℝ) + 0.0044) (he : cutSum x (P.step i).U - 2 ≤ 0.10)
    {A B : Piece n} (hA : A ∈ P.contactsAt i (P.step i).U) (hB : B ∈ P.contactsAt i (P.step i).U)
    (mA : (1 - (Column.fH:ℝ) - 0.063) ≤ (P.site i).link (P.step i).U A)
    (mB : (1 - (Column.fH:ℝ) - 0.063) ≤ (P.site i).link (P.step i).U B) : A = B := by
  have cap := P.capacity hxlp i
  refine P.heavy_unique i (P.step i).U (M := 1 - (Column.fH:ℝ) - 0.063) ?_ hA hB mA mB
  linarith [small_excess_num]

/-- **The paper's second case for the partner**: with its excess at most `0.10`, the rate at
most `z₁` and `D' ≥ 0`, at most one contact carries interval mass `1 - f_H - 0.063`. -/
theorem anchorW_unique_small (hxlp : x ∈ subtourLP n) {i : Fin P.m}
    (hr : (P.step i).rate x ≤ (Column.f:ℝ) + 0.0044) (he : cutSum x (P.step i).V - 2 ≤ 0.10)
    (ho : 0 ≤ P.orientGap (x := x) i)
    {A B : Piece n} (hA : A ∈ P.contactsAt i (P.step i).V) (hB : B ∈ P.contactsAt i (P.step i).V)
    (mA : (1 - (Column.fH:ℝ) - 0.063) ≤ (P.site i).link (P.step i).V A)
    (mB : (1 - (Column.fH:ℝ) - 0.063) ≤ (P.site i).link (P.step i).V B) : A = B := by
  have cap := P.capacityW hxlp i
  have hz : (P.step i).z x = 1 - (P.step i).rate x - (P.step i).b x := by
    unfold Region.Step.rate
    ring
  unfold orientGap at ho
  refine P.heavy_unique i (P.step i).V (M := 1 - (Column.fH:ℝ) - 0.063) ?_ hA hB mA mB
  linarith [small_excess_num]

end Reservations.Bands.Schedules
