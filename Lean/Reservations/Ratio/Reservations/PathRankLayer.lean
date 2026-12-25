import Reservations.PathSpare

/-!
# The actual two-rank inequalities at each height
The first inequality is unconditional. The second only needs the
geometric exclusion for a selected image with two exits.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.Orientation
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual Paths.Graphic
set_option maxHeartbeats 1900000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  {q : Schedule R R.children} {H S : Labels q.final.card} {J : Finset (Piece n)}
  (o : q.Orientation H J) (a : q.Assignments J S)

def rB (t : ℝ) := componentRank (q.indexed H) (q.indexed (H ∪ o.edges t)) J
def rS (S : Labels q.final.card) (t : ℝ) :=
  componentRank (q.indexed (H ∪ S)) (q.indexed (H ∪ S ∪ o.edges t)) J

def surplus (S : Labels q.final.card) (t : ℝ) :=
  o.rB t + o.rS S t -
    2*(((q.countedIsolates J t).card:ℤ)+(q.heavyClasses H J).card) + (q.uncountedHeavy J t).card

def ImageOK (S : Labels q.final.card) (t : ℝ) :=
  let M := q.indexed (H ∪ S ∪ o.edges t)
  let U := q.uncounted J t
  ∀ K ∈ Residual.selected M J U, smallImage (q.indexed (H ∪ o.edges t))
    (q.indexed (H ∪ S)) M J U K →
    3 ≤ ((inside (q.indexed H) J U K).card:ℤ)+q.extraAt H J K+
      (K ∩ taken (q.indexed H) J U).card

theorem rB_eq (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J)) (t : ℝ) :
    rank H (o.edges t) = (o.rB t:ℝ) :=
  q.local_rank (q.blocks.sub _ (mem_filter.mp hj).1) (hh.sub.trans inter_subset_right) (o.edge_sub _)

include a in
theorem rS_eq (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J)) (t : ℝ) :
    rank (H ∪ S) (o.edges t) = (o.rS S t:ℝ) :=
  q.local_rank (q.blocks.sub _ (mem_filter.mp hj).1)
    (union_subset (hh.sub.trans inter_subset_right) a.sub) (o.edge_sub _)

include a in
theorem surplus_nn (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J))
    {t : ℝ} (hu : 2 ≤ (q.uncounted J t).card) : 0 ≤ o.surplus S t := by
  have h := (a.layer hj hh o t).first_R1 hu
  rw [q.selected_count hj hh t,q.split_ordinary hj hh t] at h
  unfold surplus rB rS
  omega

include a in
theorem R1 (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J))
    {t : ℝ} (hu : 2 ≤ (q.uncounted J t).card) (ho : o.ImageOK S t) :
    let N := ((q.countedIsolates J t).card:ℤ)+(q.heavyClasses H J).card
    let j := ((q.uncountedHeavy J t).card:ℤ)
    let a := q.spare H J
    0 ≤ o.surplus S t ∧ 2*N-a-j ≤ 3*o.rS S t+2*o.surplus S t := by
  have ht : 2 ≤ (q.terminals J).card := hu.trans (card_le_card sdiff_subset)
  have hs : H ⊆ H ∪ S ∪ o.edges t := subset_union_left.trans subset_union_left
  have h := (a.layer hj hh o t).ranks hu (q.extraAt H J)
    (fun K _ => q.extraAt_nn hj hh ht K) ho
  dsimp only at h ⊢
  rw [q.selected_count hj hh t,q.split_ordinary hj hh t,q.sum_extraAt hj hh hs t,
    Nat.cast_add] at h
  exact h

end Reservations.Bands.Region.Schedule.Orientation
