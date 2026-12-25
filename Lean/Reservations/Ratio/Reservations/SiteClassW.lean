import Reservations.SiteClassLimits
import Reservations.InterleavedRank

/-!
# The partner's side of a connector site

`SiteClassLimits` states the class conditions on the tested member `U`. A connector that is
off on the second side tests the partner `W = V` (`SiteData.tested _ .offRight`) and allows
every label from `W` to `U` or the principal component (Draft line 5338). Here:

* `offLabelsW` and the partner's outside mass `outsideW` (the paper's `x_W`): its forbidden
  mass is exactly `x_W` (`forbiddenW_le`, from `ConnectorClassW.outsideW_small`, `x_W ≤ 0.063`,
  Draft lines 5180 and 5338);
* `principal_massW`: the mass from `W` into the principal component is
  `cutSum W - z - x_W`, with `z` the pair mass of the step;
* `capacityW`: the interval masses from `W` to its contacts add up to at most that, so under
  `AnchorClassW` (rate at most `f + 0.0044` and `e(W) + b - x_W ≤ 0.23`, which is the paper's
  `e(W) ≤ 0.23` when `b ≤ x_W`) the anchor of `W` is unique (`anchorW_unique_of_class`).

The `Limits` parts are also given for ranked attachments (`Ranked.deficit_le`,
`Ranked.forbidden_le`, `Ranked.forbiddenW_le`).
-/
noncomputable section
namespace Reservations.Bands.Schedules
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Pricing
set_option maxHeartbeats 2000000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n} (P : Schedules d hx)

/-- The labels allowed by an inactive connector on the second side: from the partner `W` to
`U` or the principal component. -/
def offLabelsW (i : Fin P.m) : Labels n :=
  betweenEdges (P.step i).V ((P.step i).U ∪ P.C i)

/-- The partner's outside mass `x_W`: its cut mass to neither `U` nor the principal
component. -/
def outsideW (i : Fin P.m) : ℝ :=
  ∑ e ∈ cutEdges (P.step i).V \ P.offLabelsW i, x e

/-- **The mass from the partner into the principal component** is `cutSum W - z - x_W`. -/
theorem principal_massW (i : Fin P.m) :
    ∑ e ∈ betweenEdges (P.step i).V (P.C i), x e =
      cutSum x (P.step i).V - (P.step i).z x - P.outsideW (x := x) i := by
  set s := P.step i
  have hUC : Disjoint s.U (P.C i) := P.principal_disjoint_U i
  have hVU : Disjoint s.V s.U := (P.UV_disjoint i).symm
  have hVC : Disjoint s.V (P.C i) := P.principal_disjoint_V i
  have hV : Disjoint s.V (s.U ∪ P.C i) := disjoint_union_right.mpr ⟨hVU,hVC⟩
  have hsub : P.offLabelsW i ⊆ cutEdges s.V := between_sub_cut hV
  have hcut : cutSum x s.V = ∑ e ∈ P.offLabelsW i, x e + P.outsideW (x := x) i := by
    unfold cutSum outsideW
    rw [add_comm,sum_sdiff hsub]
  have hoff : ∑ e ∈ P.offLabelsW i, x e = s.z x + ∑ e ∈ betweenEdges s.V (P.C i), x e := by
    unfold offLabelsW Region.Step.z
    rw [sum_betweenEdges x hV,pairSum_union_right x _ hUC,sum_betweenEdges x hVC,
      sum_betweenEdges x (P.UV_disjoint i),pairSum_comm x s.V s.U]
  linarith

/-- **The capacity bound for the partner.** -/
theorem capacityW (hxlp : x ∈ subtourLP n) (i : Fin P.m) :
    ∑ A ∈ P.contactsAt i (P.step i).V, (P.site i).link (P.step i).V A ≤
      cutSum x (P.step i).V - (P.step i).z x - P.outsideW (x := x) i := by
  set s := P.step i
  have hC : ∀ A ∈ P.contactsAt i s.V, A ∈ s.C := fun A hA => (mem_filter.mp hA).1
  have step1 : ∀ A ∈ P.contactsAt i s.V, (P.site i).link s.V A ≤ pairSum x s.V A := by
    intro A hA
    have hne : s.V ≠ A := (P.C_ne_ends (hC A hA)).2.symm
    unfold Region.link
    rw [ite_eq_right hne,← sum_betweenEdges x (P.C_disjoint_V (hC A hA))]
    exact sum_le_sum_of_subset_of_nonneg inter_subset_left (fun e _ _ => hxlp.1 e)
  have hdisj : (↑(P.contactsAt i s.V) : Set (Piece n)).PairwiseDisjoint id := by
    intro A hA B hB hne
    exact P.live_disjoint (P.C_live (hC A hA)) (P.C_live (hC B hB)) hne
  have union : ∑ A ∈ P.contactsAt i s.V, pairSum x s.V A =
      pairSum x s.V ((P.contactsAt i s.V).biUnion id) := by
    unfold pairSum
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_biUnion hdisj]
    rfl
  have sub : (P.contactsAt i s.V).biUnion id ⊆ P.C i := by
    intro v hv
    obtain ⟨A,hA,hvA⟩ := mem_biUnion.mp hv
    exact mem_biUnion.mpr ⟨A,hC A hA,hvA⟩
  have hdC : Disjoint s.V ((P.contactsAt i s.V).biUnion id) :=
    disjoint_of_subset_right sub (P.principal_disjoint_V i)
  have mono : pairSum x s.V ((P.contactsAt i s.V).biUnion id) ≤
      ∑ e ∈ betweenEdges s.V (P.C i), x e := by
    rw [← sum_betweenEdges x hdC]
    apply sum_le_sum_of_subset_of_nonneg _ (fun e _ _ => hxlp.1 e)
    intro e he
    obtain ⟨u,hu,v,hv,rfl⟩ := (mem_filter.mp he).2
    exact mem_filter.mpr ⟨mem_univ _,u,hu,v,sub hv,rfl⟩
  calc ∑ A ∈ P.contactsAt i s.V, (P.site i).link s.V A
      ≤ ∑ A ∈ P.contactsAt i s.V, pairSum x s.V A := sum_le_sum step1
    _ = pairSum x s.V ((P.contactsAt i s.V).biUnion id) := union
    _ ≤ ∑ e ∈ betweenEdges s.V (P.C i), x e := mono
    _ = cutSum x s.V - s.z x - P.outsideW (x := x) i := P.principal_massW i

/-- The anchor class on the partner's side. -/
structure AnchorClassW (i : Fin P.m) : Prop where
  rate_le : (P.step i).rate x ≤ (Column.f:ℝ) + 0.0044
  excess_le : cutSum x (P.step i).V - 2 + (P.step i).b x - P.outsideW (x := x) i ≤ 0.23

/-- **The anchor of the partner is unique over all trees** at a site of its class. -/
theorem anchorW_unique_of_class (hxlp : x ∈ subtourLP n) {i : Fin P.m} (h : P.AnchorClassW i)
    {A B : Piece n} (hA : A ∈ P.contactsAt i (P.step i).V) (hB : B ∈ P.contactsAt i (P.step i).V)
    (mA : (1 - (Column.fH:ℝ) - 0.05) ≤ (P.site i).link (P.step i).V A)
    (mB : (1 - (Column.fH:ℝ) - 0.05) ≤ (P.site i).link (P.step i).V B) : A = B := by
  have num : (1:ℝ) + ((Column.f:ℝ) + 0.0044) + 0.23 < 2*(1 - (Column.fH:ℝ) - 0.05) := by
    have h := Column.anchor_small_mass
    have h' : (((1:ℚ) + (Column.f + 0.0044) + 0.23 : ℚ) : ℝ) <
        ((2*(1 - Column.fH - 0.05) : ℚ) : ℝ) := by exact_mod_cast h
    push_cast at h'
    linarith
  have cap := P.capacityW hxlp i
  have hz : (P.step i).z x = 1 - (P.step i).rate x - (P.step i).b x := by
    unfold Region.Step.rate
    ring
  refine P.heavy_unique i (P.step i).V (M := 1 - (Column.fH:ℝ) - 0.05) ?_ hA hB mA mB
  linarith [h.rate_le,h.excess_le]

/-- Under the partner's class conditions any two anchors of the partner coincide. -/
theorem AnchorW.unique_of_class (hxlp : x ∈ subtourLP n) {i : Fin P.m} (h : P.AnchorClassW i)
    (a b : P.Anchor i (P.step i).V (1 - (Column.fH:ℝ) - 0.05)) : a.A = b.A :=
  P.anchorW_unique_of_class hxlp h (P.final_sub _ _ a.final) (P.final_sub _ _ b.final)
    a.heavy b.heavy

/-- The class condition on the partner's side: its outside mass is at most `0.063`. -/
structure ConnectorClassW (i : Fin P.m) : Prop where
  outsideW_small : P.outsideW (x := x) i ≤ 0.063

end Reservations.Bands.Schedules

namespace Reservations.Incidence.Plan.Attachments
open Finset TSPGap RecursiveTSP.Pricing Connectors Bands.Schedules
variable {n m k : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {Ps : Bands.Schedules d hx} {P : Plan n m} (E : Attachments P k)

/-- **The forbidden-mass part of `Limits.off` on the second side**: an attachment that tests
the partner `W` and allows the labels to `U` and the principal component has forbidden mass
`x_W ≤ 0.063`. -/
theorem forbiddenW_le {i : Fin Ps.m} (h : Ps.ConnectorClassW (x := x) i) (l : Fin k)
    (hU : E.U l = (Ps.step i).V) (hS : E.S l = Ps.offLabelsW i) :
    E.forbidden x l ≤ 0.063 := by
  unfold forbidden
  rw [hU,hS]
  exact h.outsideW_small

end Reservations.Incidence.Plan.Attachments

namespace Reservations.Incidence.Plan.Ranked
open Finset TSPGap RecursiveTSP.Pricing Bands.Schedules
variable {n m k : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {Ps : Bands.Schedules d hx} {P : Plan n m} (E : Ranked P k)

/-- The deficit part of `Limits.on` for ranked attachments. -/
theorem deficit_le {i : Fin Ps.m} (h : Ps.ConnectorClass i) (l : Fin k)
    (hU : E.U l = (Ps.step i).U) (hS : E.S l = Ps.finalLabels i (Ps.step i).U) :
    E.deficit x l ((Ps.step i).rate x) ≤ 0.145 := by
  unfold deficit
  rw [hU,hS,Ps.deficit_eq i]
  exact h.deficit_small

/-- The forbidden-mass part of `Limits.off`, first side, for ranked attachments. -/
theorem forbidden_le {i : Fin Ps.m} (h : Ps.ConnectorClass i) (l : Fin k)
    (hU : E.U l = (Ps.step i).U) (hS : E.S l = Ps.offLabels i) :
    E.forbidden x l ≤ 0.063 := by
  unfold forbidden
  rw [hU,hS,Ps.forbidden_off_eq i]
  exact h.outside_small

/-- The forbidden-mass part of `Limits.off`, second side, for ranked attachments. -/
theorem forbiddenW_le {i : Fin Ps.m} (h : Ps.ConnectorClassW (x := x) i) (l : Fin k)
    (hU : E.U l = (Ps.step i).V) (hS : E.S l = Ps.offLabelsW i) :
    E.forbidden x l ≤ 0.063 := by
  unfold forbidden
  rw [hU,hS]
  exact h.outsideW_small

end Reservations.Incidence.Plan.Ranked
