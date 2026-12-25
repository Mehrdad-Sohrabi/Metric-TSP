import Reservations.PathDecision

/-!
# Section 6.3, valid simultaneous block decisions with credit

At a designated odd center we take the genuine bypass and all-neighbor
menu. Elsewhere the independent-set release pays one third of the
positive eligible credits. The two choices preserve the same partition
into charged labels and a forest of unmarked edges.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.PriceRun
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Step Residual Route SimpleGraph Paths.Graphic Paths.Search
set_option maxHeartbeats 3400000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)}
  {B : q.BlockTrees} {S : q.PriceSeed} (P : PriceRun S B)
  (A : RegionalDirections B P.tree) (G : Edges n)

def allowance (J : Finset (Piece n)) : ℝ :=
  if (J ∩ A.edits G).Nonempty then 1-(Column.theta:ℝ)-Column.rho
  else if J ∈ q.cyclic then q.eligibleSum (q.portion P.tree J) J G/3 else 0

theorem propose (hx : x ∈ subtourLP n) (hj : J ∈ q.blocks.blocks) :
    ∃ D : P.Decision A G J, R.price * P.allowance A G J ≤ P.credit J D.kit := by
  let tree := P.atTree hj
  unfold allowance
  by_cases yes : (J ∩ A.edits G).Nonempty
  · rw [if_pos yes]
    obtain ⟨U,hU⟩ := yes
    obtain ⟨hc,ho,hu,p,t,a⟩ := A.edited_test G hj hU
    obtain ⟨z⟩ := q.jump_exists hc tree a
    obtain ⟨b,hb,eb⟩ := OnTree.realizes (a.matched tree.connect)
    obtain ⟨e,he,ea⟩ := OnTree.realizes (a.flip.matched tree.connect)
    have hv := z.toBypass.valid tree a ho hu he ea
    refine ⟨P.bypassChoice A G hj hU z hv,?_⟩
    exact le_sub_iff_add_le'.mpr (z.credit tree ho a.different he hb ea eb)
  rw [if_neg yes]
  by_cases hc : J ∈ q.cyclic
  · rw [if_pos hc]
    obtain ⟨a⟩ := q.choose_system _ J hx hc tree.forest (fun U => Even (crossings U G))
    obtain ⟨z⟩ := a.release tree
    have hv := z.valid (G:=G) tree hc (fun U hu => (a.eligible U hu).2)
    refine ⟨P.uneditedChoice A G hj yes z.kept hv rfl,?_⟩
    have h : q.eligibleSum (q.portion P.tree J) J G ≤ 3*a.credit := by
      refine le_trans ?_ a.ordered
      exact le_of_eq (sum_congr rfl (fun U _ => by split <;> simp_all only))
    have hs : 0 ≤ R.price := (d.positive R.level).le
    exact le_trans (mul_le_mul_of_nonneg_left (by linarith only [h] :
      q.eligibleSum (q.portion P.tree J) J G / 3 ≤ a.credit) hs)
      (le_sub_iff_add_le'.mpr (z.paid tree (fun _ => le_rfl)))
  rw [if_neg hc,mul_zero]
  refine ⟨P.uneditedChoice A G hj yes Subset.rfl (tree.plain G) rfl,?_⟩
  change 0 ≤ P.credit J (copies (q.portion P.tree J) P.labels,0)
  simp [credit,Route.charge_eq,cost_copies]

end Reservations.Bands.Region.Schedule.PriceRun
#print axioms Reservations.Bands.Region.Schedule.PriceRun.propose
