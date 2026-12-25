import Reservations.SoftTodayTerm

/-!
# The soft comparison on every cyclic block

Use assigned tests in the two physical inequalities for ordinary
and rerouted blocks. The former has exactly the unblocked weight.
The latter loses only the endpoint and cut allowances already charged
by the bypass. Sum both against the search prices on this block.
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

open Paths.Polygon.Problem (ρ ζ μ α)
namespace PriceRun
variable {B : q.BlockTrees} {S : q.PriceSeed} (P : PriceRun S B)
  (A : RegionalDirections B P.tree) (G : Edges n)
  {b : q.HardChoice (q.portion P.tree J) J}

theorem regular_assigned_score (hc : IsMetric c) (hx : x ∈ subtourLP n) (hj : J ∈ q.cyclic)
    (hn : ¬(J ∩ A.edits G).Nonempty) (r : b.Release)
    (par : ∀ V ∈ b.selected, Even (crossings V G)) :
    P.softGap A G J + P.prior A G J + (∑ V ∈ b.selected, P.term r ∅ V) ≤
      ζ*((A.blocks J hj).bill G).unblocked := by
  have hp : (∑ V ∈ b.selected, P.term r ∅ V) ≤ P.bestOffer A G J := by
    refine le_trans ?_ (P.physical_le A G (.inr (.inl ⟨hj,hn,b,r,par,rfl⟩)))
    rw [le_div_iff₀ (show 0 < R.price from d.positive _),mul_comm]
    refine P.score_actual r ∅ hc hx hj (fun _ _ => notMem_empty _) ?_
    exact fun V _ => by rw [survivor,sum_empty,sub_zero]; exact q.prize_nn ..
  have he : P.reduced A G J ≤ ((A.blocks J hj).bill G).unblocked := by
    rw [reduced,RegionalDirections.editExcess,not_nonempty_iff_eq_empty.mp hn,sum_empty,
      sub_zero,RegionalDirections.blockBill,dite_eq_left hj]
    exact sub_le_self _ ((A.blocks J hj).bypass_nonnegative G)
  rw [softGap,sparseGap,pendingGap,not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero]
  linarith only [hp,mul_le_mul_of_nonneg_left he zeta_nn]

theorem edited_assigned_score (hc : IsMetric c) (hx : x ∈ subtourLP n) (hq : q.Full)
    (ha : A.AllShares) (hj : J ∈ q.cyclic) (hu : U ∈ J ∩ A.edits G)
    (hp : p ∈ (A.blocks J hj).dirs.tests U)
    (a : Interior R.graph (q.indexed (q.portion P.tree J)) J U p t)
    {y : q.EditJump (q.portion P.tree J) J U} (m : SoftEdit y G p t) :
    P.softGap A G J + P.prior A G J + (∑ V ∈ m.b.selected, P.term m.r {U} V) ≤
      ζ*(∑ V ∈ J, (A.blocks J hj).adjusted G y p t V) := by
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
  have hw := (A.blocks J hj).assigned_loss G y hx hq hj tree a ho (ha J hj) hp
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

theorem soft_bound (hc : IsMetric c) (hx : x ∈ subtourLP n) (hq : q.Full)
    (ha : A.AllShares) (hs : S.chords = q.ordinaryChords) (hj : J ∈ q.cyclic) :
    P.softGap A G J ≤ ((∑ e ∈ q.portion (q.F \ q.prescribedPool) J, Incidence.mass x q.U e *
          S.book.discount P.layers e) +
          α*(∑ e ∈ B.locked J, (1-q.cap e)*(ρ-min ρ (S.book.premium (P.labels e))))) := by
  by_cases he : (J ∩ A.edits G).Nonempty
  · obtain ⟨U,hu⟩ := he
    have hb := (mem_filter.mp hj).1
    have hh := A.edited_here G hb hu
    rw [RegionalDirections.blockedIn,dite_eq_left hj] at hh
    obtain ⟨p,hp⟩ := (mem_filter.mp hh).2.2
    obtain ⟨_,_,t,a,_⟩ := q.options_mem.mp ((A.blocks J hj).dirs.tests_sub _ hp)
    obtain ⟨y⟩ := q.min_jump hj (P.atTree hb) a
    obtain ⟨m,hpay⟩ := P.rerouted_charged A G hx hq hj hs hu a y
    have bound := P.edited_assigned_score A G hc hx hq ha hj hu hp a m
    linarith only [hpay,bound]
  obtain ⟨b,r,par,hpay⟩ := P.ordinary_charged A G hx hq hj hs
  have bound := P.regular_assigned_score A G hc hx hj he r par
  linarith only [hpay,bound]

end PriceRun
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.soft_bound
