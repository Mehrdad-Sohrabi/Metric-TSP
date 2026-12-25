import Reservations.CloudJointChooser
import Reservations.SiteConnector

/-!
# Contacts, final contacts and anchors from the schedules

Draft lines 5226–5237. The data `Realized` does not record contacts, but the schedules do:
at site `i` the region graph `(P.site i).graph` joins two children by an interval label,
the principal component is `(P.step i).C` and the final children are
`(P.localPlan (P.site i)).final`. So

* `contactsAt i p` — the interval neighbours of a member `p` in the principal component;
* `finalContactsAt i p` — those that survive all removals of the region;
* `(P.site i).link p A` — the interval mass between `p` and a contact `A`.

The paper's anchor is the farthest contact in a rooted tree order, shown to be unique over
all trees by a capacity bound. The tree order is not needed to *name* it: `Anchor` is a final
contact whose interval mass is at least `M`, and `heavy_unique` proves that there is at
most one such contact once the interval mass from `p` to its contacts is below `2M`. The
numbers are `Column.anchor_small_mass` and `Column.anchor_small_excess`. What remains a claim
of the paper is the existence of a heavy final contact (the maximal-neighbour argument) and
the capacity bound itself.

The anchor link is the cheapest interval label from the member to its anchor, and it runs
from the member into the principal component (`anchorLink_links`). This supplies
`SiteConnector.keepOn_link`.

The second part compares the two ways out of the `Attachments.joined` mismatch.
-/
noncomputable section
namespace Reservations.Bands.Schedules
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Pricing
set_option maxHeartbeats 2000000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n} (P : Schedules d hx)

/-- The contacts of a member `p` at site `i`: interval neighbours in the principal component. -/
def contactsAt (i : Fin P.m) (p : Piece n) : Finset (Piece n) :=
  (P.step i).C.filter fun A => (P.site i).graph.Adj p A

/-- The final contacts: contacts that survive all removals of the region. -/
def finalContactsAt (i : Fin P.m) (p : Piece n) : Finset (Piece n) :=
  (P.contactsAt i p).filter fun A => A ∈ (P.localPlan (P.site i)).final

theorem final_sub (i : Fin P.m) (p : Piece n) : P.finalContactsAt i p ⊆ P.contactsAt i p :=
  filter_subset _ _

theorem link_nonneg' (hx' : x ∈ subtourLP n) (R : d.Region) (A B : Piece n) :
    0 ≤ R.link A B := by
  unfold Region.link
  split_ifs
  · exact le_rfl
  · exact sum_nonneg fun e _ => hx'.1 e

/-- **Uniqueness of a heavy contact.** If the interval mass from `p` to its contacts is below
`2M`, at most one contact carries interval mass at least `M`. -/
theorem heavy_unique (i : Fin P.m) (p : Piece n) {M : ℝ}
    (cap : ∑ A ∈ P.contactsAt i p, (P.site i).link p A < 2*M)
    {A B : Piece n} (hA : A ∈ P.contactsAt i p) (hB : B ∈ P.contactsAt i p)
    (mA : M ≤ (P.site i).link p A) (mB : M ≤ (P.site i).link p B) : A = B := by
  by_contra hne
  have sub : ({A,B} : Finset (Piece n)) ⊆ P.contactsAt i p := by
    intro C hC
    rcases mem_insert.mp hC with rfl|hC
    · exact hA
    · rw [mem_singleton.mp hC]
      exact hB
  have h := sum_le_sum_of_subset_of_nonneg sub
    (fun C _ _ => link_nonneg' hx (P.site i) p C)
  rw [sum_pair hne] at h
  linarith

/-- An anchor of member `p` at site `i`: a final contact of interval mass at least `M`. -/
structure Anchor (i : Fin P.m) (p : Piece n) (M : ℝ) where
  A : Piece n
  final : A ∈ P.finalContactsAt i p
  heavy : M ≤ (P.site i).link p A

/-- Under the capacity bound the anchor does not depend on any choice. -/
theorem Anchor.unique {i : Fin P.m} {p : Piece n} {M : ℝ}
    (cap : ∑ A ∈ P.contactsAt i p, (P.site i).link p A < 2*M) (a b : P.Anchor i p M) :
    a.A = b.A :=
  P.heavy_unique i p cap (P.final_sub i p a.final) (P.final_sub i p b.final) a.heavy b.heavy

theorem contact_nonempty {i : Fin P.m} {p A : Piece n} (h : A ∈ P.contactsAt i p) :
    (P.contactEdges i p A).Nonempty :=
  ((mem_filter.mp h).2).2

open Assembly.Discount.Cutoff.Quotient.Listing in
/-- Choose a cheapest interval label and use the greatest symmetric edge
number when prices tie. The minimum is always over a nonempty set. -/
def anchorLink {i : Fin P.m} {p A : Piece n} (h : A ∈ P.contactsAt i p) : Label n :=
  letI := Assembly.Discount.Cutoff.Quotient.Listing.order (fun e => OrderDual.toDual (c e))
    Paths.Graphic.Scan.number Paths.Graphic.Scan.number_inj
  (P.contactEdges i p A).max' (P.contact_nonempty h)

open Assembly.Discount.Cutoff.Quotient.Listing in
theorem anchorLink_eq {i : Fin P.m} {p A : Piece n} (h : A ∈ P.contactsAt i p)
    (fallback : Label n) :
    P.anchorLink h = cheapest c (P.contactEdges i p A) fallback := by
  rw [cheapest,winner,dite_eq_left (P.contact_nonempty h)]
  rfl

theorem anchorLink_spec {i : Fin P.m} {p A : Piece n} (h : A ∈ P.contactsAt i p) :
    P.anchorLink h ∈ P.contactEdges i p A ∧
      ∀ e ∈ P.contactEdges i p A, c (P.anchorLink h) ≤ c e :=
  by
    rw [P.anchorLink_eq h (P.anchorLink h)]
    exact Assembly.Discount.Cutoff.Quotient.Listing.cheapest_spec c (P.contact_nonempty h) _

/-- The anchor link runs from the member into the principal component. -/
theorem anchorLink_links {i : Fin P.m} {p A : Piece n} (h : A ∈ P.contactsAt i p) :
    Links p (P.C i) (P.anchorLink h) := by
  have hm := (P.anchorLink_spec h).1
  have hb := (mem_inter.mp hm).1
  obtain ⟨u,hu,v,hv,heq⟩ := (mem_filter.mp hb).2
  have hA : A ∈ (P.step i).C := (mem_filter.mp h).1
  exact ⟨u,hu,v,mem_biUnion.mpr ⟨A,hA,hv⟩,heq⟩

end Reservations.Bands.Schedules

/-! ## The `Attachments.joined` mismatch: cost of base-connected endpoint sets

If the endpoint set `A` of a reserved edge is shrunk to a part of the tested member that is
joined in the base, every label from the rest of the member to a set `Z` outside it becomes
forbidden. With `Z` the partner and the principal component, this is exactly the mass the
paper allows when it lets "every label from p to its partner or `C₀`" restore the connector
(Draft lines 5325–5329), so the paper's bound `0.063` no longer applies. -/

namespace Reservations.Incidence.Plan.Attachments
open Finset TSPGap RecursiveTSP.Pricing
variable {n m k : ℕ} {P : Plan n m} (E : Attachments P k)

theorem forbidden_ge (i : Fin k) {x : Vec n} (hx : ∀ e, 0 ≤ x e) {Z : Finset (Fin n)}
    (hS : E.S i ⊆ betweenEdges (E.A i) (E.B i)) (hA : E.A i ⊆ E.U i)
    (hZ : Disjoint Z (E.U i)) :
    ∑ e ∈ betweenEdges (E.U i \ E.A i) Z, x e ≤ E.forbidden x i := by
  unfold forbidden
  apply sum_le_sum_of_subset_of_nonneg _ (fun e _ _ => hx e)
  intro e he
  obtain ⟨u,hu,v,hv,heq⟩ := (mem_filter.mp he).2
  have hu' := mem_sdiff.mp hu
  have hv' : v ∉ E.U i := disjoint_left.mp hZ hv
  have hcut : e ∈ cutEdges (E.U i) := by
    rw [heq]
    exact mem_cutEdges_pair.mpr (.inl ⟨hu'.1,hv'⟩)
  refine mem_sdiff.mpr ⟨hcut,fun hs => ?_⟩
  obtain ⟨a,ha,b,hb,heq'⟩ := (mem_filter.mp (hS hs)).2
  rw [heq] at heq'
  rcases Sym2.eq_iff.mp heq' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact hu'.2 ha
  · exact hv' (hA ha)

end Reservations.Incidence.Plan.Attachments
