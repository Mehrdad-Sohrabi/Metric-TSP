import Reservations.CausalFamily

/-!
# The removal order and the decision order

The realized removals are enumerated by `Schedules.key`: lower levels first and, in one
region, later removals first. So a larger index is decided earlier in the sense of
`DecidedBefore` (higher regions first, earlier removals first): `decided_of_lt`.

With the separation of `SiteClasses` this gives the two inputs of `stableC` for a family of
realized connectors ordered by decreasing index:

* `labels_below`: the realized links of a removal with a smaller index cross no member of
  the site (the `low` condition, with the site's own index as threshold);
* `crossing_index`: a label that is live at site `l` and crosses a member of site `j`
  belongs to a site with `j ≤ l` (so the cores agree at the tests from the threshold on
  whenever the choices agree at the connectors decided earlier: the `par` condition).
-/
noncomputable section
namespace Reservations.Bands.Schedules
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Pricing
set_option maxHeartbeats 2000000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n} (P : Schedules d hx)

theorem rest_card_lt (i : Fin P.m) : (P.step i).rest.card < (P.step i).live.card := by
  have hU : (P.step i).U ∈ (P.step i).live := (P.avail i).left
  have hV : (P.step i).V ∈ (P.step i).live.erase (P.step i).U :=
    mem_erase.mpr ⟨(P.avail i).adj.ne.symm,(P.avail i).right⟩
  have h1 := card_erase_lt_of_mem hV
  have h2 := card_erase_lt_of_mem hU
  unfold Region.Step.rest
  omega

/-- **A larger index is decided earlier.** -/
theorem decided_of_lt {j c : Fin P.m} (h : j < c) : P.DecidedBefore c j := by
  rcases P.rank h with hl|⟨he,hcard⟩
  · exact .inl hl
  · by_cases hs : P.site c = P.site j
    · right; right
      refine ⟨hs,?_⟩
      have hne : P.step c ≠ P.step j := by
        intro heq
        have : P.enum c = P.enum j := Sigma.subtype_ext hs heq
        exact (ne_of_gt h) (P.enum.injective this)
      have hj : P.step j ∈ (P.localPlan (P.site c)).steps := by
        rw [hs]
        exact P.in_plan j
      have hc : P.step c ∈ (P.localPlan (P.site c)).steps := P.in_plan c
      rcases (P.localPlan (P.site c)).order _ hc _ hj hne with h1|h1
      · exact h1
      · exfalso
        have h2 := card_le_card h1
        have h3 := P.rest_card_lt j
        omega
    · right; left
      exact ⟨he,hs⟩

namespace Realized
variable {P} {T : Labels n} (Q : Realized P T)

/-- The realized links of a removal with a smaller index cross no member of the site. -/
theorem labels_below {o i : Fin P.m} (h : o < i) {X : Piece n} (hX : X ∈ (P.step i).ends) :
    Q.plan.a o ∉ cutEdges X ∧ Q.plan.b o ∉ cutEdges X ∧ Q.plan.alt o ∉ cutEdges X :=
  Q.site_labels_separated (P.decided_of_lt h) hX

end Realized

/-- A label live at site `l` that crosses a member of site `j` has `j ≤ l`. -/
theorem crossing_index {j l : Fin P.m} {A B : Piece n} (hA : A ∈ (P.step l).live)
    (hB : B ∈ (P.step l).live) {u v : Fin n} (hu : u ∈ A) (hv : v ∈ B) {X : Piece n}
    (hX : X ∈ (P.step j).ends) (hc : s(u,v) ∈ cutEdges X) : j ≤ l := by
  by_contra hlt
  exact P.not_cross (P.decided_of_lt (lt_of_not_ge hlt)) hA hB hu hv hX hc

end Reservations.Bands.Schedules
