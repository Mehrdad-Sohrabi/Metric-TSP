import Reservations.PathEditLoss
import Reservations.PathStoppedQuiet

/-! # Charging precisely the odd ends of the actual unmarked bypass -/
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

variable {B : q.BlockTrees} {S : q.PriceSeed}

namespace RegionalDirections
variable {T : Labels q.final.card} (A : RegionalDirections B T) (G : Edges n)

def endCharge : Edges n →+ ℝ where
  toFun F := ∑ V ∈ A.blockedSites G, (crossings V F:ℝ)
  map_zero' := by simp [crossings]
  map_add' _ _ := by simp [crossed,sum_add_distrib]

theorem branch_price (hj : J ∈ q.blocks.blocks) (z : q.EditJump H J U) :
    A.endCharge G {z.jump.link} ≤ z.oddEnds G := by
  have nn (V) : 0 ≤ EditJump.oddEnd G V := ite_nonneg le_rfl zero_le_one
  have head (V) (hv : V ∈ A.blockedSites G) : EditJump.oddEnd G V = 1 :=
    ite_eq_right (A.blocked_info G hv).2
  have each (V) (hv : V ∈ A.blockedSites G) :
      (crossings V {z.jump.link}:ℝ) ≤
        (if V = z.route.a then EditJump.oddEnd G z.route.a else 0) +
        (if V = z.route.b then EditJump.oddEnd G z.route.b else 0) := by
    have h₁ : (crossings V {z.jump.link}:ℝ) ≤ 1 := by
      have he : crossings V {z.jump.link} ≤ 1 :=
        (Multiset.card_le_card (Multiset.filter_le _ _)).trans_eq (Multiset.card_singleton _)
      exact_mod_cast he
    by_cases ha : V = z.route.a
    · subst V
      rw [ite_eq_left rfl,head _ hv,ite_eq_right z.route.link.ne,add_zero]
      exact h₁
    by_cases hb : V = z.route.b
    · subst V
      rw [ite_eq_left rfl,head _ hv,ite_eq_right z.route.link.ne.symm,zero_add]
      exact h₁
    have hV := q.final_sub (q.ordinary_final (A.blocked_info G hv).1)
    have hsub (K) (hk : K ∈ J) := q.final_sub (q.blocks.sub _ hj hk)
    have hz : z.jump.link ∉ cutEdges V := absent
      (R.children_disjoint hV (hsub _ (mem_erase.mp z.route.left).2) ha)
      (R.children_disjoint hV (hsub _ (mem_erase.mp z.route.right).2) hb) z.pair
    rw [Route.quiet (G:={z.jump.link}) (by simpa using hz),ite_eq_right ha,
      ite_eq_right hb,add_zero,Nat.cast_zero]
  refine (sum_le_sum each).trans ?_
  rw [sum_add_distrib,sum_ite_eq',sum_ite_eq',EditJump.oddEnds]
  apply add_le_add <;> split <;> first | exact le_rfl | exact nn _

end RegionalDirections

namespace PriceRun.Decision
variable {P : PriceRun S B} {A : RegionalDirections B P.tree} (D : P.Decision A G J)

def ends := A.endCharge G (copies D.free D.index)

theorem unedited (hn : ¬(J ∩ A.edits G).Nonempty) : D.ends = 0 := by
  refine sum_eq_zero fun V hv => Nat.cast_eq_zero.mpr (Route.quiet fun i hi => ?_)
  obtain ⟨e,he,rfl⟩ := mem_copies.mp hi
  have hs : e ∈ P.stopped := by_contra fun h => hn (D.change ⟨_,mem_sdiff.mpr ⟨he,h⟩⟩)
  exact P.quiet A G hv hs (D.belongs _ he)

theorem edited (hj : J ∈ q.blocks.blocks) (z : q.EditJump H J U)
    (hm : ∀ i ∈ D.free, i ∉ P.stopped → D.index i = z.jump.link) :
    D.ends ≤ z.oddEnds G := by
  refine le_trans ?_ (A.branch_price G hj z)
  refine sum_le_sum fun V hv => Nat.cast_le.mpr ?_
  have sub : (D.free.filter fun i => D.index i ∈ cutEdges V) ⊆ D.free \ P.stopped := by
    intro i hi
    obtain ⟨he,hx⟩ := mem_filter.mp hi
    exact mem_sdiff.mpr ⟨he,fun hs => P.quiet A G hv hs (D.belongs _ he) hx⟩
  unfold crossings copies
  rw [Multiset.filter_map,Multiset.card_map]
  change (D.free.filter fun i => D.index i ∈ cutEdges V).card ≤ _
  by_cases hh : z.jump.link ∈ cutEdges V
  · rw [Multiset.filter_singleton,ite_eq_left hh,Multiset.card_singleton]
    exact (card_le_card sub).trans D.single
  have h₀ : D.free.filter (fun i => D.index i ∈ cutEdges V) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun i hi => hh ?_
    obtain ⟨he,hn⟩ := mem_sdiff.mp (sub hi)
    rw [← hm _ he hn]
    exact (mem_filter.mp hi).2
  rw [h₀,card_empty]
  exact Nat.zero_le _

end PriceRun.Decision
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.PriceRun.Decision.edited
