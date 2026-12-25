import Reservations.PathEditedSides

/-! # Section 6.3, total reduction in one edit

The odd endpoints cannot have positive unblocked weight. Counting all
odd endpoints also covers the number of blocked ones. The two tree
neighbors pay different corrections and the other omitted adjacencies
are bounded together by the edited child's available incidence.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Step Residual Route SimpleGraph Paths.Graphic Paths.Search Exposure
set_option maxHeartbeats 3900000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {H : Labels q.final.card}
  {U V W p t : Piece n} {l : Label q.final.card → Label n} {G : Edges n}
  {e : Label q.final.card} {z : q.EditJump H J U}

namespace EditJump

def oddEnd (G : Edges n) (V : Piece n) : ℝ := if Even (crossings V G) then 0 else 1

def oddEnds (z : q.EditJump H J U) (G : Edges n) :=
  oddEnd G z.route.a + oddEnd G z.route.b

theorem gain_nn (z : q.EditJump H J U) (G p t V) : 0 ≤ z.gain G p t V :=
  ite_nonneg le_rfl (le_max_left _ _)

end EditJump

namespace OrientedBlock
variable {T : Labels q.final.card} (b : q.OrientedBlock J T H) (G : Edges n)
  (z : q.EditJump H J U)

theorem end_loss (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (ha : b.bypass = J) (V) :
    b.afterDplus G V ≤ b.away G z V +
      (if V = z.route.a then (1-EditJump.oddEnd G z.route.a)*(Column.f:ℝ) else 0) +
      (if V = z.route.b then (1-EditJump.oddEnd G z.route.b)*(Column.f:ℝ) else 0) := by
  have cap (W) : b.afterDplus G W ≤ (1-EditJump.oddEnd G W)*(Column.f:ℝ) := by
    rw [EditJump.oddEnd]
    split
    · simpa using b.afterDplus_cap G hx hq hj ha W
    next hn =>
      have h := b.afterDplus_eligible G W
      rw [eligibleAt,ite_eq_right hn] at h
      simpa using h
  rw [away]
  by_cases h : V = z.route.a
  · subst V
    simpa [z.route.link.ne] using cap z.route.a
  by_cases h' : V = z.route.b
  · subst V
    simpa [z.route.link.ne.symm] using cap z.route.b
  simp [h,h']

theorem away_loss (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (tree : q.OnTree H J l) (a : Interior R.graph (q.indexed H) J U p t)
    (ho : U ∈ q.ordinary) (ha : b.bypass = J) (hp : p ∈ b.dirs.tests U) (V) :
    b.away G z V ≤ z.gain G p t V + q.bond q.F U V +
      (if V = p then (Column.fH:ℝ)+q.loss U-1 else 0) +
      (if V = t then 2*(Column.f:ℝ)+q.loss U-1 else 0) := by
  by_cases h : V = p
  · subst V
    rw [ite_eq_left rfl,ite_eq_right a.different,add_zero,
      q.trim_ne (q.ordinary_final ho) (q.blocks.sub _ tree.member (mem_erase.mp a.flip.right.1).2)
        a.flip.right.2]
    exact le_trans (b.pre_loss G hx hq hj tree a ho (b.dirs.one_way hp) z)
      (add_le_add (le_add_of_nonneg_left (z.gain_nn ..)) le_rfl)
  by_cases h' : V = t
  · subst V
    rw [ite_eq_right a.different.symm,add_zero,ite_eq_left rfl,
      q.trim_ne (q.ordinary_final ho) (q.blocks.sub _ tree.member (mem_erase.mp a.right.1).2)
        a.right.2]
    exact le_trans (b.next_loss G hx hq hj tree a ho ha z)
      (add_le_add (le_add_of_nonneg_left (z.gain_nn ..)) le_rfl)
  rw [ite_eq_right h,ite_eq_right h',add_zero,add_zero,away]
  split
  · exact add_nonneg (z.gain_nn ..) (q.bond_nn hx ..)
  next hn =>
    have hm : V ∉ z.mask p t := by
      simp only [EditJump.mask,mem_insert,mem_singleton,not_or]
      exact ⟨h,h',not_or.mp hn⟩
    rw [EditJump.gain,ite_eq_right hm,trim]
    exact (b.afterDplus_eligible G V).trans
      (sub_le_iff_le_add.mp (le_max_right _ _))

theorem edit_loss (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (tree : q.OnTree H J l) (a : Interior R.graph (q.indexed H) J U p t)
    (ho : U ∈ q.ordinary) (ha : b.bypass = J) (hp : p ∈ b.dirs.tests U) :
    (b.bill G).unblocked - (b.bill G).dPlus ≤ (∑ V ∈ J, z.gain G p t V) +
      (4-z.oddEnds G)*(Column.f:ℝ) + Column.fH + Column.theta + (cutSum x U - 2) := by
  have h₁ := sum_le_sum (s:=J) (fun V _ => b.end_loss G z hx hq hj ha V)
  have h₂ := sum_le_sum (s:=J) (fun V _ => b.away_loss G z hx hq hj tree a ho ha hp V)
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

end OrientedBlock
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.OrientedBlock.edit_loss
