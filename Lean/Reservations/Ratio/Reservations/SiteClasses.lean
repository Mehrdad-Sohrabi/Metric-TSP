import Reservations.ConnectorClasses

/-!
# Later sites avoid the members of earlier sites

The `later` condition of `Family.causalAt_of_product` asks that the choice-dependent labels of
a later connector do not change the counts at the members of an earlier one. For realized
sites this follows from the region structure, with the decision order of Draft §12.5:
higher regions first, and in one region earlier removals first (`DecidedBefore`).

`separated`: if `i` is decided before `l`, every label joining two pieces that are live at
`l` has both ends on the same side of each member of `i`. The pair, the second link, the
repair and the anchor links of `l` are such labels, and so is any label between two final
children of `l`'s region (a displaced edge). Each of them crosses no member of `i`
(`site_labels_separated`).
-/
noncomputable section
namespace Reservations.Bands.Schedules
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Pricing
set_option maxHeartbeats 2000000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n} (P : Schedules d hx)

/-- The decision order of the connectors: higher regions first, regions of one level in any
fixed order, and within a region the earlier removal first. -/
def DecidedBefore (i l : Fin P.m) : Prop :=
  (P.site l).level < (P.site i).level ∨
  ((P.site l).level = (P.site i).level ∧ P.site i ≠ P.site l) ∨
  (P.site i = P.site l ∧ (P.step l).live ⊆ (P.step i).rest)

theorem end_cell {i : Fin P.m} {X : Piece n} (hX : X ∈ (P.step i).ends) :
    d.Cell (P.site i).level X ∧ X ⊆ (P.site i).P :=
  (P.site i).mem_children.mp ((P.avail i).sub (Region.Step.ends_sub (P.avail i) hX))

theorem live_cell {l : Fin P.m} {A : Piece n} (hA : A ∈ (P.step l).live) :
    d.Cell (P.site l).level A ∧ A ⊆ (P.site l).P :=
  (P.site l).mem_children.mp ((P.avail l).sub hA)

/-- **Separation.** A label between two pieces live at `l` has both ends on the same side of
each member of a site decided before `l`. -/
theorem separated {i l : Fin P.m} (h : P.DecidedBefore i l) {A B : Piece n}
    (hA : A ∈ (P.step l).live) (hB : B ∈ (P.step l).live) {u v : Fin n} (hu : u ∈ A)
    (hv : v ∈ B) {X : Piece n} (hX : X ∈ (P.step i).ends) : (u ∈ X ↔ v ∈ X) := by
  obtain ⟨cX,sX⟩ := P.end_cell hX
  have uP : u ∈ (P.site l).P := (P.live_cell hA).2 hu
  have vP : v ∈ (P.site l).P := (P.live_cell hB).2 hv
  rcases h with h|⟨he,hne⟩|⟨he,hsub⟩
  · -- a lower region lies inside one child of the higher one, or outside it
    have hle : (P.site l).level + 1 ≤ (P.site i).level := by omega
    constructor
    · intro huX
      exact (P.site l).upper.mono cX hle uP huX vP
    · intro hvX
      exact (P.site l).upper.mono cX hle vP hvX uP
  · -- two regions of one level are disjoint
    have hP : (P.site i).P ≠ (P.site l).P := fun e => hne (Region.P_injective e)
    have hlev : (P.site l).level + 1 = (P.site i).level + 1 := by omega
    have up_l : d.Cell ((P.site i).level+1) (P.site l).P := hlev ▸ (P.site l).upper
    have dis : Disjoint (P.site i).P (P.site l).P := (P.site i).upper.separate up_l hP
    have nu : u ∉ X := fun h' => disjoint_left.mp dis (sX h') uP
    have nv : v ∉ X := fun h' => disjoint_left.mp dis (sX h') vP
    exact ⟨fun h' => absurd h' nu,fun h' => absurd h' nv⟩
  · -- in one region the members of `i` are no longer live at `l`
    have hXr : X ∉ (P.step i).rest := disjoint_left.mp (Region.Step.disjoint_ends _) hX
    have hXl : X ∉ (P.step l).live := fun h' => hXr (hsub h')
    have cA := P.live_cell hA
    have cB := P.live_cell hB
    rw [← he] at cA cB
    have dA : Disjoint X A := cX.separate cA.1 (fun e => hXl (e ▸ hA))
    have dB : Disjoint X B := cX.separate cB.1 (fun e => hXl (e ▸ hB))
    have nu : u ∉ X := fun h' => disjoint_left.mp dA h' hu
    have nv : v ∉ X := fun h' => disjoint_left.mp dB h' hv
    exact ⟨fun h' => absurd h' nu,fun h' => absurd h' nv⟩

/-- Such a label crosses no member of the earlier site. -/
theorem not_cross {i l : Fin P.m} (h : P.DecidedBefore i l) {A B : Piece n}
    (hA : A ∈ (P.step l).live) (hB : B ∈ (P.step l).live) {u v : Fin n} (hu : u ∈ A)
    (hv : v ∈ B) {X : Piece n} (hX : X ∈ (P.step i).ends) : s(u,v) ∉ cutEdges X := by
  have iff := P.separated h hA hB hu hv hX
  rw [mem_cutEdges_pair]
  rintro (⟨h₁,h₂⟩|⟨h₁,h₂⟩)
  · exact h₂ (iff.mp h₁)
  · exact h₂ (iff.mpr h₁)

theorem C_live {l : Fin P.m} {B : Piece n} (hB : B ∈ (P.step l).C) : B ∈ (P.step l).live := by
  obtain ⟨a,_,heq⟩ := (P.avail l).comp
  rw [heq] at hB
  exact mem_of_mem_erase (mem_of_mem_erase (RecursiveTSP.Price.Exposure.mem_component.mp hB).1)

theorem ends_live {l : Fin P.m} {A : Piece n} (hA : A ∈ (P.step l).ends) :
    A ∈ (P.step l).live :=
  Region.Step.ends_sub (P.avail l) hA

/-- A label from a member of `l` into its principal component crosses no member of a site
decided before `l`: this covers the second link, the repair and the anchor links of `l`. -/
theorem member_to_principal {i l : Fin P.m} (h : P.DecidedBefore i l) {p : Piece n}
    (hp : p ∈ (P.step l).ends) {e : Label n} (he : Links p (P.C l) e) {X : Piece n}
    (hX : X ∈ (P.step i).ends) : e ∉ cutEdges X := by
  obtain ⟨u,hu,v,hv,rfl⟩ := he
  obtain ⟨B,hB,hvB⟩ := mem_biUnion.mp hv
  exact P.not_cross h (P.ends_live hp) (P.C_live hB) hu hvB hX

namespace Realized
variable {P} {T : Labels n} (Q : Realized P T)

/-- The realized pair, second link and repair of a later site cross no member of an earlier
site. -/
theorem site_labels_separated {i l : Fin P.m} (h : P.DecidedBefore i l) {X : Piece n}
    (hX : X ∈ (P.step i).ends) :
    Q.plan.a l ∉ cutEdges X ∧ Q.plan.b l ∉ cutEdges X ∧ Q.plan.alt l ∉ cutEdges X := by
  have hU : (P.step l).U ∈ (P.step l).ends := mem_insert_self _ _
  have hV : (P.step l).V ∈ (P.step l).ends := mem_insert_of_mem (mem_singleton_self _)
  refine ⟨?_,?_,?_⟩
  · obtain ⟨u,hu,v,hv,heq⟩ := Q.plan.pair l
    rw [Q.left] at hu
    rw [Q.right] at hv
    rw [heq]
    exact P.not_cross h (P.ends_live hU) (P.ends_live hV) hu hv hX
  · have hl := Q.plan.second l
    rw [Q.right,Q.principal] at hl
    exact P.member_to_principal h hV hl hX
  · have hl := Q.plan.allowed l _ (Q.plan.cheap l)
    rw [Q.left,Q.principal] at hl
    exact P.member_to_principal h hU hl hX

end Realized
end Reservations.Bands.Schedules
