import Reservations.SiteCapacity

/-!
# The class of connector sites and the mass terms of `Limits`

Draft §§12.4–12.5. The paper places connectors only at the primary sites still in question,
and its numbers rest on a few class conditions at such a site. Two of the mass terms of
`Connectors.Limits` are identities in the step's quantities, so the class conditions give
them directly:

* an active connector allows every interval label from the tested member `U` to its final
  contacts (`finalLabels`, Draft line 5277). Then `1 + z + e(U)` less this mass is the
  paper's `d_p` (Draft line 5270), the mass from `U` into the principal component off these
  labels (`deficit_eq`, `memberDeficit`), so it is nonnegative;
* an inactive connector on the first side allows every label from `U` to its partner or the
  principal component (`offLabels`, Draft line 5338). Its forbidden mass is then exactly
  the step's outside mass `b` (`forbidden_off_eq`).

`ConnectorClass` collects the class conditions of a site in question, as read from the
draft: the rate window `f ≤ z ≤ z₁ = f + 0.0044` (line 4823), the excess `e(U) ≤ 0.23`
(line 5232), `d_p < 0.145` (lines 5201 and 5237, `d_p ≤ d_i`), and the outside mass
`x_p ≤ 0.063` (lines 5180 and 5338). From it: the anchor class (`toAnchor`, so the anchor
of `U` is unique, `SiteCapacity.lean`), and the rate, deficit and forbidden-mass parts of
`Limits` for attachments with these allowed labels (`deficit_le`, `forbidden_le`).
-/
noncomputable section
namespace Reservations.Bands.Schedules
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Pricing
set_option maxHeartbeats 2000000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n} (P : Schedules d hx)

/-- The interval labels from member `p` to its final contacts. -/
def finalLabels (i : Fin P.m) (p : Piece n) : Labels n :=
  (P.finalContactsAt i p).biUnion (P.contactEdges i p)

theorem finalLabels_sub (i : Fin P.m) :
    P.finalLabels i (P.step i).U ⊆ betweenEdges (P.step i).U (P.C i) := by
  intro e he
  obtain ⟨A,hA,heA⟩ := mem_biUnion.mp he
  have hAC : A ∈ (P.step i).C := (mem_filter.mp (P.final_sub i _ hA)).1
  obtain ⟨u,hu,v,hv,rfl⟩ := (mem_filter.mp (mem_inter.mp heA).1).2
  exact mem_filter.mpr ⟨mem_univ _,u,hu,v,mem_biUnion.mpr ⟨A,hAC,hv⟩,rfl⟩

/-- The paper's `d_p` for the tested member: its mass into the principal component off the
interval labels to final contacts. -/
def memberDeficit (i : Fin P.m) : ℝ :=
  ∑ e ∈ betweenEdges (P.step i).U (P.C i) \ P.finalLabels i (P.step i).U, x e

theorem memberDeficit_nonneg (hxlp : x ∈ subtourLP n) (i : Fin P.m) :
    0 ≤ P.memberDeficit i :=
  sum_nonneg fun e _ => hxlp.1 e

/-- **`1 + z + e(U)` less the interval mass to final contacts is `d_p`** (Draft line 5270). -/
theorem deficit_eq (i : Fin P.m) :
    1 + (P.step i).rate x + (cutSum x (P.step i).U - 2) -
        ∑ e ∈ P.finalLabels i (P.step i).U, x e = P.memberDeficit i := by
  have h := P.principal_mass i
  have hs := sum_sdiff (f := x) (P.finalLabels_sub i)
  unfold memberDeficit
  linarith

/-- The labels allowed by an inactive connector on the first side: from `U` to its partner
or the principal component. -/
def offLabels (i : Fin P.m) : Labels n :=
  betweenEdges (P.step i).U ((P.step i).V ∪ P.C i)

/-- **The forbidden mass of an inactive connector is the outside mass `b`.** -/
theorem forbidden_off_eq (i : Fin P.m) :
    ∑ e ∈ cutEdges (P.step i).U \ P.offLabels i, x e = (P.step i).b x := by
  unfold Region.Step.b Region.Step.forbidden offLabels
  congr 1
  ext e
  simp only [mem_sdiff,betweenEdges,mem_filter,mem_univ,true_and,mem_union,C]
  constructor
  · rintro ⟨hc,hn⟩
    refine ⟨⟨hc,fun ⟨u,hu,v,hv,he⟩ => hn ⟨u,hu,v,.inr hv,he⟩⟩,
      fun ⟨u,hu,v,hv,he⟩ => hn ⟨u,hu,v,.inl hv,he⟩⟩
  · rintro ⟨⟨hc,h1⟩,h2⟩
    refine ⟨hc,fun ⟨u,hu,v,hv,he⟩ => ?_⟩
    rcases hv with hv|hv
    · exact h2 ⟨u,hu,v,hv,he⟩
    · exact h1 ⟨u,hu,v,hv,he⟩

/-- The class conditions of a primary connector site still in question, on its tested
member, as read from the draft (lines 4823, 5180, 5201, 5232, 5237, 5338). -/
structure ConnectorClass (i : Fin P.m) : Prop where
  rate_low : (Column.f:ℝ) ≤ (P.step i).rate x
  rate_high : (P.step i).rate x ≤ (Column.f:ℝ) + 0.0044
  excess : cutSum x (P.step i).U - 2 ≤ 0.23
  deficit_small : P.memberDeficit i ≤ 0.145
  outside_small : (P.step i).b x ≤ 0.063

namespace ConnectorClass
variable {P} {i : Fin P.m} (h : P.ConnectorClass i)
include h

theorem toAnchor : P.AnchorClass i := ⟨h.rate_high,h.excess⟩

/-- The anchor of the tested member is unique at a site of the class. -/
theorem anchor_unique (hxlp : x ∈ subtourLP n)
    (a b : P.Anchor i (P.step i).U (1 - (Column.fH:ℝ) - 0.05)) : a.A = b.A :=
  Anchor.unique_of_class P hxlp h.toAnchor a b

end ConnectorClass

end Reservations.Bands.Schedules

namespace Reservations.Incidence.Plan.Attachments
open Finset TSPGap RecursiveTSP.Pricing Connectors Bands.Schedules
variable {n m k : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {Ps : Bands.Schedules d hx} {P : Plan n m} (E : Attachments P k)

/-- **The deficit part of `Limits.on`**: an attachment that tests the member `U` of a site
of the class, at the site's rate, and allows the interval labels to final contacts has
deficit at most `0.145`. -/
theorem deficit_le {i : Fin Ps.m} (h : Ps.ConnectorClass i) (l : Fin k)
    (hU : E.U l = (Ps.step i).U) (hS : E.S l = Ps.finalLabels i (Ps.step i).U) :
    deficit E x l ((Ps.step i).rate x) ≤ 0.145 := by
  unfold deficit
  rw [hU,hS,Ps.deficit_eq i]
  exact h.deficit_small

/-- **The forbidden-mass part of `Limits.off`**: an attachment that tests the member `U` of a
site of the class and allows the labels to the partner and the principal component has
forbidden mass at most `0.063`. -/
theorem forbidden_le {i : Fin Ps.m} (h : Ps.ConnectorClass i) (l : Fin k)
    (hU : E.U l = (Ps.step i).U) (hS : E.S l = Ps.offLabels i) :
    E.forbidden x l ≤ 0.063 := by
  unfold forbidden
  rw [hU,hS,Ps.forbidden_off_eq i]
  exact h.outside_small

/-- **The rate window of `Limits`** at a site of the class, with the site's rate as `z`. -/
theorem rate_window {i : Fin Ps.m} (h : Ps.ConnectorClass i) :
    (Column.f:ℝ) ≤ (Ps.step i).rate x ∧ (Ps.step i).rate x ≤ (Column.f:ℝ) + 0.0044 :=
  ⟨h.rate_low,h.rate_high⟩

end Reservations.Incidence.Plan.Attachments
