import Reservations.PathMiddleIndex

/-!
# Lemma 6.3, from retained predecessor labels to the common portions

For each ordinary--ordinary prescription the common low-priced
portion has mass no greater than the path adjacency, and the covering
premium is no greater than the predecessor's capped search price.
-/
noncomputable section
namespace Reservations.Grid
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Bands
open Region.Schedule Paths.Global Paths.Graphic Paths.Search Paths.Polygon.Problem
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {K : Labels n}

namespace PriceFamily
variable {S : ∀ R, (L.localPlan R).PriceSeed} (P : PriceFamily L S) {C : ChildTrees d}
  (hc : IsMetric c) (ht : IsKruskal (-c) K)
  (sub : ∀ R, (P.bases.optimized R).lift ⊆ C.tree R)

def markedLinks (sub : ∀ R, (P.bases.optimized R).lift ⊆ C.tree R) :=
  ((C.fullPrescription K).withMid (P.bases.middleSet K sub)).links L hc ht

def previousMargin (R) (e : Label (L.localPlan R).final.card) :=
  (1-(L.localPlan R).cap e)*(ρ-min ρ ((S R).book.premium ((P.search R).labels e)))

theorem retention (R) (e : ↥(P.bases.middleEdges R)) :
    let a := P.markedLinks hc ht sub
    let i := P.bases.middleIndex K sub ⟨R,e⟩
    a.s i = R.price ∧ a.ledger.m i ≤ (L.localPlan R).cap e.val ∧
      a.π i ≤ min ρ ((S R).book.premium ((P.search R).labels e.val)) := by
  intro a i
  let q := L.localPlan R
  let b := C.adj R (P.bases.asChild sub R e)
  have hp : a.s i = R.price := by
    change ((C.fullPrescription K).link i).price = _
    rw [P.bases.ordinary_link K sub R e]
    rfl
  have he := P.bases.middle_fixed R e.property
  have he' := (P.search R).contains (mem_union_left _ he)
  have hl : b.labels = labels q.U e.val := P.bases.labels_eq sub R e
  refine ⟨hp,?_,le_min (a.cap i) ?_⟩
  · have hsub : a.lowSet i ⊆ labels q.U e.val := by
      refine (filter_subset _ _).trans ?_
      change ((C.fullPrescription K).link i).bundle L ⊆ _
      rw [P.bases.ordinary_link K sub R e]
      exact fun _ h => hl ▸ (b.selected L h).2
    have hm : a.ledger.m i = min 1 (a.lowMass i) := a.total i
    rw [hm,Region.Schedule.cap,← (S R).book.sum_mass x ((P.search R).search.sub he')]
    exact min_le_min le_rfl (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hx.1 _)
  have hd := (P.search R).bought.label _ he'
  have hcheapest : c (a.least i) ≤ c ((P.search R).labels e.val) := by
    change c (((C.fullPrescription K).link i).cheapest) ≤ _
    rw [P.bases.ordinary_link K sub R e]
    exact b.cheapest.2 _ (hl.symm ▸ hd)
  have h₁ := a.price i
  rw [hp] at h₁
  have h₂ : R.price*(1+(S R).book.premium ((P.search R).labels e.val)) =
      c ((P.search R).labels e.val) + R.price*(S R).tracking ((P.search R).labels e.val) := by
    rw [Book.premium,← add_assoc]
    exact q.label_price _ _ _ _
  have h₃ : 0 < R.price := d.positive _
  apply le_of_mul_le_mul_left _ h₃
  linarith only [h₁,h₂,hcheapest,mul_nonneg h₃.le
    ((S R).nonneg ((P.search R).labels e.val))]

theorem margin_paid (R) (e : ↥(P.bases.middleEdges R)) :
    R.price*P.previousMargin R e.val ≤
      portionMargin (P.markedLinks hc ht sub) (P.bases.middleIndex K sub ⟨R,e⟩) := by
  obtain ⟨h₁,h₂,h₃⟩ := P.retention hc ht sub R e
  let a := P.markedLinks hc ht sub
  let i : Fin a.count := P.bases.middleIndex K sub ⟨R,e⟩
  change R.price*_ ≤ a.s i*(1-a.ledger.m i)*(ρ-a.π i)
  change a.s i = R.price at h₁
  rw [previousMargin,h₁,← mul_assoc]
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (sub_le_sub_left h₂ _) (d.positive R.level).le)
    (sub_le_sub_left h₃ _) (sub_nonneg.mpr (min_le_left _ _))
    (mul_nonneg (d.positive _).le
      (sub_nonneg.mpr ((P.markedLinks hc ht sub).ledger.each _)))

end PriceFamily
end Reservations.Grid
