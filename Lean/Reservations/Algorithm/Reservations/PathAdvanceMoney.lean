import Reservations.PathAdvanceUnspent

/-! # Mass and price constraints at a genuinely unpaid leaf -/
noncomputable section
namespace Reservations.Bands.Region.Schedule.MissBatch
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
open Paths.Price (eps z₀)
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {W U : Piece n}
  {H T : Labels q.final.card} (M : q.MissBatch H T J)

theorem due_price (hx : x ∈ subtourLP n) (hq : q.Full) (hw : W ∈ M.claims) :
    M.leftAt W ≤ Paths.Global.T * (M.due (M.claimant W) - z₀) ∧
    M.leftAt W ≤ 0.019071 ∧
    M.leftAt W ≤ M.receipts W + Paths.Global.T * (2*(Column.f:ℝ)) - ((Column.R:ℝ)-1) := by
  have p := M.claimant_pressed hx hw
  have h := M.double_mass hx p.host
  rw [p.sole,sum_singleton] at h
  have r := (M.receipts_cap p.terminal).1
  rw [p.two,Nat.cast_ofNat] at r
  have z := mul_le_mul_of_nonneg_left (M.double_cap hx hq p.host) rate_constants.2.2.2
  rw [M.leftAt_eq hx hw,rate]
  exact ⟨by linarith only [h,r,cutFacts.2.2.2.1],
    by linarith only [h,r,z,pay_limits.2.2.2.1],by linarith only [h,z]⟩

theorem money_values :
    Paths.Global.T * (2*(Column.f:ℝ)) + eps + (Paths.Price.bp:ℝ)*0.099 ≤ (Column.R:ℝ)-1 := by
  norm_num [Paths.Global.T,Paths.Price.T,Paths.Price.bp,eps,Column.f,Column.v,Column.R,
    Column.B,Column.zeta,Column.mu,Column.rho]

theorem strong_senders (hx : x ∈ subtourLP n) (hq : q.Full) (hw : W ∈ M.claims)
    (hl : 0 < M.leftAt W) :
    ∃ V Y, V ≠ Y ∧ q.SecondChord J (M.claimant W) W V ∧
      q.SecondChord J (M.claimant W) W Y ∧
      0.099 < q.bond q.F V W ∧ 0.099 < q.bond q.F Y W ∧
      0.2659 < q.bond q.F V W + q.bond q.F Y W := by
  have p := M.claimant_pressed hx hw
  obtain ⟨V,Y,ne,eq⟩ := card_eq_two.mp p.two
  have cuts := (p.short_bounds hx (mem_filter.mp hw).2).2.1
  rw [externalMass,eq,sum_pair ne] at cuts
  have h := hl.trans_le (M.due_price hx hq hw).2.2
  rw [M.as_senders p.terminal,eq,sum_pair ne,solo,solo] at h
  refine ⟨V,Y,ne,p.choices (by rw [eq];simp),p.choices (by rw [eq];simp),?_,?_,cuts⟩
  · by_contra! low
    linarith only [h,money_values,min_le_left (eps:ℝ) ((Paths.Price.bp:ℝ)*q.bond q.F Y W),
      min_le_right (eps:ℝ) ((Paths.Price.bp:ℝ)*q.bond q.F V W),
      mul_le_mul_of_nonneg_left low betaFacts.2.1]
  by_contra! low
  linarith only [h,money_values,min_le_left (eps:ℝ) ((Paths.Price.bp:ℝ)*q.bond q.F V W),
    min_le_right (eps:ℝ) ((Paths.Price.bp:ℝ)*q.bond q.F Y W),
    mul_le_mul_of_nonneg_left low betaFacts.2.1]

end Reservations.Bands.Region.Schedule.MissBatch
#print axioms Reservations.Bands.Region.Schedule.MissBatch.strong_senders
