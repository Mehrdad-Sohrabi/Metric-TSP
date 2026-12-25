import Reservations.CloudJointCombined
import Reservations.SectionFiveComputed
import Reservations.MixedComputed
import Reservations.MatrixOptima

/-! The two sections of the numerical grid are discharged by their
respective checked endpoint results. This entry also states the bounds
for an arbitrary real subtour solution and for a minimizing solution. -/
noncomputable section
namespace Reservations.Manuscript
open Statement Finset RecursiveTSP TSPGap
set_option maxRecDepth 12000
set_option maxHeartbeats 6500000

/-- A single exact upper bound, valid uniformly in the number of cities. -/
theorem unrounded_ratio_verified :
    Statement.Ratio Set.univ ≤ 64971449331 / 43317200000 := by
  have eq : uniform = 64971449331 / 43317200000 := by
    norm_num [uniform, Column.margin, Column.lower, Column.upper]
  rw [Statement.ratio_eq, ← eq]
  exact ratio_le uniform_pos.le (fun _ _ hn _ hc =>
    RoundsAt.opt (fun _ hx => joint_heads_pool_unrounded nonmixed_endpoints
      Exterior.CertKernel.Mixed.mixed_endpoints_checked joint_settlement hn hc hx) hn hc uniform_pos)

theorem proved_slack :
    1499899562692 / 1000000000000 - (64971449331 / 43317200000 : ℝ) =
      3776189 / 27073250000000000 := by norm_num

theorem integrality_ratio_verified :
    Statement.Ratio Set.univ < 1499899562692/1000000000000 :=
  ratio_of_checked_grids nonmixed_endpoints Exterior.CertKernel.Mixed.mixed_endpoints_checked

theorem manuscript_tour_verified {n : ℕ} (hn : 3 ≤ n) {c x : Vec n}
    (hc : IsMetric c) (hx : x ∈ subtourLP n) : DraftTour c x :=
  joint_heads_pool_tour nonmixed_endpoints Exterior.CertKernel.Mixed.mixed_endpoints_checked
    joint_settlement hn hc hx

theorem manuscript_matrix_verified
    {n : ℕ} (hn : 3 ≤ n) (c x : Fin n → Fin n → ℝ)
    (hc : Statement.Metric c) (hx : Statement.Subtour x) :
    ∃ σ : Equiv.Perm (Fin n),
      let L := (∑ i, ∑ j, c i j * x i j) / 2
      let cost := ∑ i, c (σ i) (σ (finRotate n i))
      cost ≤ (1499899562692 / 1000000000000 : ℝ) * L ∧
      (0 < L → cost < (1499899562692 / 1000000000000 : ℝ) * L) := by
  obtain ⟨d,hd,rfl⟩ := of_matrix hc
  obtain ⟨y,hy,rfl⟩ := of_subtour hx
  obtain ⟨σ,hσ⟩ := tour_minimum (table d)
  obtain ⟨v,w,hw,hle,hlt⟩ := manuscript_tour_verified hn hd hy
  have hm : tourOpt d ≤ tourCost d w := tourOpt_le hd ⟨v,w,hw,le_rfl⟩
  refine ⟨σ,?_⟩
  dsimp only
  rw [hσ,opt_eq hn,← value]
  exact ⟨hm.trans hle,fun hp => hm.trans_lt (hlt hp)⟩

theorem manuscript_optimum_verified
    {n : ℕ} (hn : 3 ≤ n) (c : Fin n → Fin n → ℝ) (hc : Statement.Metric c) :
    OPT c ≤ (1499899562692 / 1000000000000 : ℝ) * LP c ∧
    (0 < LP c → OPT c < (1499899562692 / 1000000000000 : ℝ) * LP c) := by
  obtain ⟨x,hx,hval⟩ := lp_minimum hn c
  obtain ⟨d,hd,rfl⟩ := of_matrix hc
  obtain ⟨y,hy,rfl⟩ := of_subtour hx
  rw [← hval,← value,opt_eq hn]
  obtain ⟨v,w,hw,hle,hlt⟩ := manuscript_tour_verified hn hd hy
  have hm : tourOpt d ≤ tourCost d w := tourOpt_le hd ⟨v,w,hw,le_rfl⟩
  exact ⟨hm.trans hle,fun hp => hm.trans_lt (hlt hp)⟩

end Reservations.Manuscript

#check @Reservations.Manuscript.integrality_ratio_verified
#print axioms Reservations.Manuscript.manuscript_tour_verified

#print axioms Reservations.Manuscript.integrality_ratio_verified
#print axioms Reservations.Manuscript.manuscript_matrix_verified
#print axioms Reservations.Manuscript.manuscript_optimum_verified

#print axioms Reservations.Manuscript.unrounded_ratio_verified
#print axioms Reservations.Manuscript.proved_slack
