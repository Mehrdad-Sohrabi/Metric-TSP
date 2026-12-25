import Reservations.RegionalCredit

/-! Price the base and the attachment increment at the same exit mean.
The scale is kept even when it exceeds one in the first row. -/
noncomputable section
namespace Reservations.Exterior.Controls.Region.Stage
open Finset TSPGap Exchange Trees Score Trees.RegionList
open scoped Classical
set_option maxHeartbeats 3200000
set_option maxRecDepth 6200
variable {n : ℕ} {x c : Vec (n+1)} {D : Finset (Shore (n+1))}
    {P : Shore n} (L : RegionList c x D) (hx : x ∈ subtourLP (n+1))
    (ν : TreeDist n (internal x))

def securedDemand (P : Shore n) (s : Stage) :=
  demandAt L s P - excess x P/2 - (s0*excess x P + tollAt L false P) +
    secured (listAt L P) (share P x) (fun U => s.incrementAt (share P x U)) (excess x P)

theorem scaled_demand (hν : IsMaxEntropyLimit ν) (h : eligible L P)
    (hP : P.Nonempty) (hp : 0 < ν.probEvent (InducesTreeOn P))
    (hi : excess x P < 2) {s : Stage} (a : s.allowed (excess x P)) (hm : s.mix = false)
    (r : ℝ) (hr : 0 ≤ r) :
    Score.scale r (excess x P)*securedDemand L P s ≤
      r*(3/4*s.multiplier (excess x P)*scoreAt L hx ν s P hp) := by
  have sub (U) (hu : U ∈ listAt L P) : U ⊆ P := by
    obtain ⟨d,rfl,rfl⟩ := available L h.1 U hu
    exact d.sub
  have labs (U) (hu : U ∈ listAt L P) : labels P U ⊆ cutEdges (P.image Fin.castSucc) :=
    outer_in_cut (image_subset_image (sub U hu))
  have sep (U) (hu : U ∈ listAt L P) (V) (hv : V ∈ listAt L P) (ne : U ≠ V) :
      Disjoint (labels P U) (labels P V) :=
    outer_apart (image_subset_image (sub U hu)) (by
      refine disjoint_left.mpr fun k hk hk' => ?_
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
      obtain ⟨j,hj,eq⟩ := mem_image.mp hk'
      exact disjoint_left.mp (list_disjoint L h.1 U hu V hv ne) hi (Fin.castSucc_injective n eq ▸ hj))
  have eq (U) (hu : U ∈ listAt L P) : lpCost (indicator (labels P U)) x = share P x U := by
    obtain ⟨d,h₁,h₂⟩ := available L h.1 U hu
    rw [← h₁,← h₂]
    exact d.lp_indicator
  have he := excess_nn hx P hP
  have ht : 0 ≤ s0*excess x P+tollAt L false P := add_nonneg
    (mul_nonneg (by norm_num [s0,φ]) he) (toll_nn L hx h false)
  refine secured_scaled _ _ _ _ he hi (attachment_interval hx ν hν P hP hi).1
    (demand_bound L hx h.1 s) ht hr (all_shares L hx h.1) (fun U _ => increment_nn _ _)
    (fun U _ => prob_nn hx ν hp U) ?_ ?_ (conditional_payment L hx ν hν h hP hp hi a hm)
  · intro U hu
    rw [← eq U hu]
    exact Conditioned.decrease P hx ν hν hP hp (labs U hu)
  refine le_trans ?_ (lost_mass P hx ν hν hP hp _ (labels P) labs sep)
  exact sum_le_sum fun U hu => by rw [eq U hu]; exact le_rfl

def scaledAward (P : Shore n) :=
  let e := excess x P
  let r := if e ≤ 1 then (Column.rH:ℝ) else lateRate e
  (Column.cQ:ℝ)*(Score.scale r e * securedDemand L P (nonmixed e))

theorem scaled_award (hν : IsMaxEntropyLimit ν) (h : eligible L P)
    (hP : P.Nonempty) (hp : 0 < ν.probEvent (InducesTreeOn P))
    (hi : excess x P < 2) :
    scaledAward L P ≤
      (Column.extCost:ℝ)*scoreAt L hx ν (nonmixed (excess x P)) P hp := by
  have hq : 0 ≤ (Column.cQ:ℝ) := by norm_num [Column.cQ]
  simp only [scaledAward,nonmixed]
  split
  · rename_i he
    have ha : Stage.ordinary.allowed (excess x P) := he
    have u := scaled_demand L hx ν hν h hP hp hi ha rfl (Column.rH:ℝ)
      (by norm_num [Column.rH])
    rw [multiplier] at u
    linarith only [mul_le_mul_of_nonneg_left u hq,
      mul_le_mul_of_nonneg_right common_rate.1 (score_nn L hx ν hν h hP hp hi ha)]
  rename_i he
  have h1 := (lt_of_not_ge he).le
  have ha : Stage.last.allowed (excess x P) := ⟨h1,hi.le⟩
  have hr : 0 ≤ lateRate (excess x P) := by
    norm_num [lateRate,Column.rB,thirdFactor,cr]
    linarith only [hi]
  have u := scaled_demand L hx ν hν h hP hp hi ha rfl _ hr
  have eq (q : ℝ) : lateRate (excess x P)*(3/4*Stage.last.multiplier (excess x P)*q) =
      (Column.rB:ℝ)*(3/4*cr .high*q) := by
    have hpos := third_pos h1 hi.le
    unfold lateRate multiplier thirdRate
    field_simp
  rw [eq] at u
  linarith only [mul_le_mul_of_nonneg_left u hq,
    mul_le_mul_of_nonneg_right common_rate.2.1 (score_nn L hx ν hν h hP hp hi ha)]

end Reservations.Exterior.Controls.Region.Stage
#print axioms Reservations.Exterior.Controls.Region.Stage.scaled_award
