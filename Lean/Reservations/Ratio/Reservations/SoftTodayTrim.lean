import Reservations.SoftTodayWeights
import Reservations.PathEditLoss

/-!
# Charging only assigned witnesses after a rerouting

Outside the two distinguished neighbors, a site with zero assigned
weight contributes nothing positive to the bill. On these neighbors the
mask already cancels the gain. Thus we can discard every unassigned
witness without weakening the edit bound.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.OrientedBlock
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Step Residual Route SimpleGraph Paths.Graphic Paths.Search Exposure
set_option maxHeartbeats 3900000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {H T : Labels q.final.card}
  {U V p t : Piece n} {l : Label q.final.card → Label n}
  (b : q.OrientedBlock J T H) (G : Edges n) (z : q.EditJump H J U)

def adjusted (p t V : Piece n) :=
  if 0 < b.dirs.weight G V then z.gain G p t V else 0

theorem adjusted_nn (p t V) : 0 ≤ b.adjusted G z p t V := ite_nonneg (z.gain_nn ..) le_rfl

theorem adjusted_info (I : q.Indexing) (hx : x ∈ subtourLP n) (hj : J ∈ q.cyclic)
    (h : 0 < b.adjusted G z p t V) :
    0 < z.gain G p t V ∧ b.adjusted G z p t V ≤ b.dirs.weight G V ∧
      b.adjusted G z p t V = q.prize H J V - q.bond q.F U V := by
  have hw : 0 < b.dirs.weight G V := by
    by_contra hn
    rw [adjusted,ite_eq_right hn] at h
    exact lt_irrefl _ h
  rw [adjusted,ite_eq_left hw] at h ⊢
  have ht := (z.gain_info hx h).2.2.2
  exact ⟨h,by rw [ht,(b.paid_test G I hx hj hw).2.2.1]; exact sub_le_self _ (q.bond_nn hx ..),ht⟩

theorem assigned_away (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (tree : q.OnTree H J l) (a : Interior R.graph (q.indexed H) J U p t)
    (ho : U ∈ q.ordinary) (ha : b.bypass = J) (hp : p ∈ b.dirs.tests U) (V) :
    b.away G z V ≤ b.adjusted G z p t V + q.bond q.F U V +
      (if V = p then (Column.fH:ℝ)+q.loss U-1 else 0) +
      (if V = t then 2*(Column.f:ℝ)+q.loss U-1 else 0) := by
  have h := b.away_loss G z hx hq hj tree a ho ha hp V
  by_cases hv : 0 < b.dirs.weight G V
  · rw [adjusted,ite_eq_left hv]
    exact h
  rw [adjusted,ite_eq_right hv]
  by_cases hn : V = p ∨ V = t
  · have hm : V ∈ z.mask p t := by
      rcases hn with rfl|rfl <;> simp [EditJump.mask]
    rw [EditJump.gain,ite_eq_left hm] at h
    exact h
  obtain ⟨np,nt⟩ := not_or.mp hn
  rw [ite_eq_right np,ite_eq_right nt,add_zero,add_zero,zero_add]
  refine le_trans ?_ (q.bond_nn hx ..)
  rw [away]
  split
  · exact le_rfl
  rw [afterDplus]
  split
  · exact sub_nonpos.mpr ((le_of_not_gt hv).trans (b.dirs.bypass_nn G b.bypass V))
  exact le_rfl

theorem assigned_loss (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (tree : q.OnTree H J l) (a : Interior R.graph (q.indexed H) J U p t)
    (ho : U ∈ q.ordinary) (ha : b.bypass = J) (hp : p ∈ b.dirs.tests U) :
    (b.bill G).unblocked - (b.bill G).dPlus ≤ (∑ V ∈ J, b.adjusted G z p t V) +
      (4-z.oddEnds G)*(Column.f:ℝ) + Column.fH + Column.theta + (cutSum x U - 2) := by
  have h₁ := sum_le_sum (s:=J) (fun V _ => b.end_loss G z hx hq hj ha V)
  have h₂ := sum_le_sum (s:=J) (fun V _ => b.assigned_away G z hx hq hj tree a ho ha hp V)
  have h₃ : (∑ V ∈ J, q.bond q.F U V) ≤ cutSum x U - q.loss U := by
    rw [← (q.reception_full U).resolve_right (not_not.mpr (q.ordinary_final ho))]
    exact sum_le_sum_of_subset_of_nonneg (q.blocks.sub _ tree.member) (fun _ _ _ => q.bond_nn hx ..)
  have hp' := (mem_erase.mp a.flip.right.1).2
  have ht' := (mem_erase.mp a.right.1).2
  have hleft := (mem_erase.mp z.route.left).2
  have hright := (mem_erase.mp z.route.right).2
  simp only [sum_add_distrib,sum_ite_eq',hp',ht',hleft,hright,ite_true] at h₁ h₂
  have hl : q.loss U ≤ (Column.theta:ℝ) := (mem_filter.mp ho).2.1
  rw [b.afterDplus_total G hx hj,EditJump.oddEnds]
  linarith only [h₁,h₂,h₃,hl]

def remaining (p t : Piece n) := J.filter fun i => 0 < b.adjusted G z p t i

theorem remaining_sum (p t : Piece n) :
    (∑ i ∈ b.remaining G z p t, b.adjusted G z p t i) = ∑ i ∈ J, b.adjusted G z p t i := by
  rw [remaining,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  split
  · exact rfl
  next hn => exact le_antisymm (b.adjusted_nn G z ..) (le_of_not_gt hn)

end Reservations.Bands.Region.Schedule.OrientedBlock
#print axioms Reservations.Bands.Region.Schedule.OrientedBlock.assigned_loss
