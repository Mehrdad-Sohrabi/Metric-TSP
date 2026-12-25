import Reservations.PathSoftScore

/-!
# Section 6.3, charging the actual strategy by any polygon selection

Choose any set of positive witnesses avoiding only the hard edges.
On an edited block take any shortest bypass attached to the tested
predecessor. The resulting inequality contains exactly the remaining
weighted score, predecessor saving and the physical target. It needs
no independent choice of backup labels or compatibility hypotheses.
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

open Paths.Polygon.Problem (ρ ζ μ)
namespace PriceRun
variable {B : q.BlockTrees} {S : q.PriceSeed} (P : PriceRun S B)
  (A : RegionalDirections B P.tree) (G : Edges n)
  {b : q.HardChoice (q.portion P.tree J) J}

theorem regular_score (hc : IsMetric c) (hx : x ∈ subtourLP n) (hj : J ∈ q.cyclic)
    (hn : ¬(J ∩ A.edits G).Nonempty) (r : b.Release)
    (par : ∀ V ∈ b.selected, Even (crossings V G)) :
    P.softGap A G J + P.prior A G J + (∑ V ∈ b.selected, P.term r ∅ V) ≤
      ζ*(∑ V ∈ J, q.eligibleAt (q.portion P.tree J) J G V) := by
  have hp : (∑ V ∈ b.selected, P.term r ∅ V) ≤ P.bestOffer A G J := by
    refine le_trans ?_ (P.physical_le A G (.inr (.inl ⟨hj,hn,b,r,par,rfl⟩)))
    rw [le_div_iff₀ (show 0 < R.price from d.positive _),mul_comm]
    refine P.score_actual r ∅ hc hx hj (fun _ _ => notMem_empty _) ?_
    exact fun V _ => by rw [survivor,sum_empty,sub_zero]; exact q.prize_nn ..
  have he : P.reduced A G J ≤ ∑ V ∈ J, q.eligibleAt (q.portion P.tree J) J G V := by
    rw [reduced,RegionalDirections.editExcess,not_nonempty_iff_eq_empty.mp hn,sum_empty,
      sub_zero,RegionalDirections.blockBill,dite_eq_left hj]
    exact (sub_le_self _ ((A.blocks J hj).bypass_nonnegative G)).trans
      ((A.blocks J hj).positive_le G hx hj)
  rw [softGap,sparseGap,pendingGap,not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero]
  linarith only [hp,mul_le_mul_of_nonneg_left he zeta_nn]

theorem edited_score (hc : IsMetric c) (hx : x ∈ subtourLP n) (hq : q.Full)
    (ha : A.AllShares) (hj : J ∈ q.cyclic) (hu : U ∈ J ∩ A.edits G)
    (hp : p ∈ (A.blocks J hj).dirs.tests U)
    (a : Interior R.graph (q.indexed (q.portion P.tree J)) J U p t)
    {y : q.EditJump (q.portion P.tree J) J U} (m : SoftEdit y G p t) :
    P.softGap A G J + P.prior A G J + (∑ V ∈ m.b.selected, P.term m.r {U} V) ≤
      ζ*(∑ V ∈ J, y.gain G p t V) := by
  have ht := P.physical_le A G (J:=J) (.inr (.inr ⟨hj,U,hu,p,t,a,y,m,rfl⟩))
  have hb := (mem_filter.mp hj).1
  let tree := P.atTree hb
  obtain ⟨_,ho,odd,_⟩ := A.edited_test G hb hu
  have hs : (∑ V ∈ m.b.selected, P.term m.r {U} V) ≤ P.softScore m.r {U}/R.price := by
    rw [le_div_iff₀ (show 0 < R.price from d.positive _),mul_comm]
    refine P.score_actual m.r {U} hc hx hj (fun _ hv => m.after_ne hx tree a odd hv) ?_
    intro V hv
    have he : q.bond q.F V U = q.bond q.F U V := by
      unfold bond
      rw [pairSum_comm x V U]
      by_cases h : (q.indexed q.F).Adj V U
      · rw [ite_eq_left h,ite_eq_left h.symm]
      rw [ite_eq_right h,ite_eq_right (fun h' => h h'.symm)]
    rw [survivor,sum_singleton,he,← (y.gain_info hx (m.positive _ hv)).2.2.2]
    exact (m.positive _ hv).le
  have hw := (A.blocks J hj).edit_loss G y hx hq hj tree a ho (ha J hj) hp
  have heq : J ∩ A.edits G = {U} :=
    eq_singleton_iff_unique_mem.mpr ⟨hu,fun _ h' => card_le_one.mp (A.one_per_block G hb) _ h' _ hu⟩
  have he : (Column.B:ℝ) = Column.f*ζ := by simp [Column.B,ζ]
  have hf := bypass_floor
  rw [softGap,sparseGap,pendingGap,reduced,RegionalDirections.editExcess,heq,card_singleton,
    Nat.cast_one,sum_singleton,RegionalDirections.blockBill,dite_eq_left hj,he]
  rw [editScore,he] at ht
  rw [he] at hf
  unfold EditJump.oddEnds at hw
  dsimp only at ht
  linarith only [mul_le_mul_of_nonneg_left hw zeta_nn,ht,hf,hs]

theorem regular_selection (hc : IsMetric c) (hx : x ∈ subtourLP n) (hj : J ∈ q.cyclic)
    (hn : ¬(J ∩ A.edits G).Nonempty) {F : Finset (Piece n)} (sub : F ⊆ J)
    (pos : ∀ V ∈ F, 0 < q.eligibleAt (q.portion P.tree J) J G V)
    (sp : Sparse (q.indexed (q.portion P.tree J)) F) :
    ∃ b : q.HardChoice (q.portion P.tree J) J, ∃ r : b.Release, b.selected = F ∧
    P.softGap A G J + P.prior A G J + (∑ V ∈ F, P.term r ∅ V) ≤
      ζ*(∑ V ∈ J, q.eligibleAt (q.portion P.tree J) J G V) := by
  have hh (V) (hv : V ∈ F) : Even (crossings V G) ∧ 0 < q.prize (q.portion P.tree J) J V := by
    have h := pos V hv
    rw [eligibleAt] at h
    split at h
    · exact ⟨‹_›,h⟩
    exact (lt_irrefl _ h).elim
  let tree := P.atTree (mem_filter.mp hj).1
  obtain ⟨b,rfl⟩ := hard_choice hx hj tree sub (fun _ h => (hh _ h).2) sp
  obtain ⟨r⟩ := b.release tree
  exact ⟨b,r,rfl,P.regular_score A G hc hx hj hn r (fun _ h => (hh _ h).1)⟩

theorem edited_selection (hc : IsMetric c) (hx : x ∈ subtourLP n) (hq : q.Full)
    (ha : A.AllShares) (hj : J ∈ q.cyclic) (hu : U ∈ J ∩ A.edits G)
    (hp : p ∈ (A.blocks J hj).dirs.tests U)
    (a : Interior R.graph (q.indexed (q.portion P.tree J)) J U p t)
    (y : q.EditJump (q.portion P.tree J) J U)
    {F : Finset (Piece n)} (sub : F ⊆ J) (pos : ∀ V ∈ F, 0 < y.gain G p t V)
    (sp : Sparse (q.indexed (q.portion P.tree J)) F) :
    ∃ b : q.HardChoice (q.portion P.tree J) J, ∃ r : b.Release, b.selected = F ∧
    P.softGap A G J + P.prior A G J + (∑ V ∈ F, P.term r {U} V) ≤
      ζ*(∑ V ∈ J, y.gain G p t V) := by
  let tree := P.atTree (mem_filter.mp hj).1
  obtain ⟨b,rfl⟩ := hard_choice hx hj tree sub
    (fun _ h => (y.gain_info hx (pos _ h)).2.2.1) sp
  obtain ⟨r⟩ := b.release tree
  let m : SoftEdit y G p t := ⟨b,r,pos⟩
  exact ⟨b,r,rfl,P.edited_score A G hc hx hq ha hj hu hp a m⟩

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.regular_selection
#print axioms Reservations.Bands.Region.Schedule.PriceRun.edited_selection
