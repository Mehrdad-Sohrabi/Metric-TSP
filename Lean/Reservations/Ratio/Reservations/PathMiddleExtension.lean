import Reservations.PathPaperPrice

/-!
# Section 6, extending the set of middle links

ChildTrees.fullPrescription starts with an empty set of middle links.
Any subset of the link indices can be marked without changing the
physical links, path deficit, purchase flows or retention table.
Each added summand of Z_mid is nonnegative, and Portions.fixed covers
the entire sum. In particular a comparison for the ordinary-heavy
prescriptions extends to all links.
-/
noncomputable section
namespace Reservations
open TSPGap Finset Classical RecursiveTSP Column Grid Bands.Schedules Paths.Global
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
section General
variable {n : ℕ} {c x : Vec n} {D : Bands c x} {hx : x ∈ subtourLP n}
    {K : Labels n} (a : Prescription D) (L : D.Schedules hx) (hc : IsMetric c)
    (ht : IsKruskal (-c) K) {M N : Finset (Fin a.count)}

theorem Grid.Prescription.midLoss_mono (h : M ⊆ N) :
    ((a.withMid M).links L hc ht).ledger.midLoss ≤
      ((a.withMid N).links L hc ht).ledger.midLoss := by
  let p := (a.links L hc ht).ledger
  change (∑ i ∈ M, p.s i * (1-p.m i) * ((rho:ℝ)-p.π i)) ≤
    ∑ i ∈ N, p.s i * (1-p.m i) * ((rho:ℝ)-p.π i)
  exact sum_le_sum_of_subset_of_nonneg h fun i _ _ =>
    mul_nonneg (mul_nonneg (p.pos i) (sub_nonneg.mpr (p.each i))) (sub_nonneg.mpr (p.cap i))

theorem path_b_nonneg : 0 ≤ (b:ℝ)/t := by
  have h := (Rat.cast_nonneg (K := ℝ)).mpr (by decide +kernel : 0 ≤ b/t)
  rwa [Rat.cast_div] at h

theorem Grid.Prescription.middle_mono (h : M ⊆ N) :
    middle ((a.withMid M).links L hc ht) ≤ middle ((a.withMid N).links L hc ht) :=
  mul_le_mul_of_nonneg_left (a.midLoss_mono L hc ht h) path_b_nonneg

theorem Grid.Prescription.flows_withMid (M : Finset (Fin a.count))
    {tab : Retention.Table} {z : ℝ}
    (h : Purchase.Offer.Diagram.OnFlows (a.links L hc ht) tab z) :
    Purchase.Offer.Diagram.OnFlows ((a.withMid M).links L hc ht) tab z := by
  obtain ⟨D',ok,lam,size,all,good,off,tree,pool,pay,est⟩ := h
  exact .diagram D' ok lam size all good off tree pool pay est

variable {L hc} {W : Realized L K} {H : Labels n} {r : Fin n} {g : Ledger} {u : TourTerms}

theorem Grid.Prescription.comparisons_mono (ht : IsKruskal (-c) H) (sub : M ⊆ N)
    (h : PaperComparisons hc ((a.withMid M).links L hc ht) W r g u) :
    PaperComparisons hc ((a.withMid N).links L hc ht) W r g u := by
  refine ⟨h.tree,⟨h.tour.total,?_,h.tour.tokens,h.tour.tour⟩,h.localPrice,h.edits⟩
  exact h.tour.triangle.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (a.middle_mono L hc ht sub) v_pos.le))

theorem Grid.ChildTrees.full_mid_empty (C : ChildTrees D) (K : Labels n) :
    (C.fullPrescription K).mid = ∅ := by
  exact map_empty _

theorem Grid.ChildTrees.full_midLoss_zero (C : ChildTrees D) (L : D.Schedules hx)
    (hc : IsMetric c) (ht : IsKruskal (-c) K) :
    ((C.fullPrescription K).links L hc ht).ledger.midLoss = 0 := by
  rw [Portions.midLoss,show ((C.fullPrescription K).links L hc ht).ledger.mid = ∅ from
    C.full_mid_empty K,sum_empty]

end General

section Full
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {K T : Labels (n+1)} {L : D.Schedules hx} {hc : IsMetric c}
    {ht : IsKruskal (-c) K} {C : ChildTrees D} {tab : Retention.Table}

theorem Assembly.BuyOpen.withMid (h : Assembly.BuyOpen hc L ht C tab)
    (M : Finset (Fin (C.fullPrescription K).count)) :
    ∀ z : ℚ, (z:ℝ) ∈ Set.Ioo (0:ℝ) 1 → (z:ℝ) ∉ tab.cuts →
      Purchase.Offer.Diagram.OnFlows (((C.fullPrescription K).withMid M).links L hc ht) tab z :=
  fun z hz hcut => (C.fullPrescription K).flows_withMid L hc ht M (h z hz hcut)

theorem Review.pathAt_mono (a : Prescription D) (L : D.Schedules hx) (hc : IsMetric c)
    (ht : IsKruskal (-c) K) (W : Realized L T)
    (credit : D.Region → Bands.Region.Step (n+1) → ℝ) (β : ℝ)
    {M N : Finset (Fin a.count)} (h : M ⊆ N) :
    pathAt hc ((a.withMid M).links L hc ht) W credit β ≤
      pathAt hc ((a.withMid N).links L hc ht) W credit β := by
  have hm := a.middle_mono L hc ht h
  unfold Paths.Global.middle at hm
  unfold pathAt
  linarith only [hm]

/-- Use the unchanged purchase certificate with arbitrary middle links.
Only the payment inequality for that choice remains to be supplied. -/
theorem Assembly.assemble_withMid (hn : 3 ≤ n+1) (hc : IsMetric c)
    (unit : lpCost c x = 1) (ht : IsKruskal (-c) K) (W : Realized L T)
    (C : ChildTrees D) (tab : Retention.Table)
    (M : Finset (Fin (C.fullPrescription K).count))
    (credit : D.Region → Bands.Region.Step (n+1) → ℝ)
    (buy : Assembly.BuyOpen hc L ht C tab)
    (q : ℝ) (ext : q ≤ 3/2-tourOpt c+precision+(Collection.extMultiplier:ℝ)*missingMass c x D.u)
    (paid : let m := metricData hn hc hx unit ht
      Assembly.pricedBill hc (((C.fullPrescription K).withMid M).links L hc ht) W credit tab q ≤
        allowanceTotal W (optimalOffers W hc (m.H D.u) (m.D D.u))) :
    let m := metricData hn hc hx unit ht
    Nonempty (PricedHead.Local hc ht W (m.H D.u) (m.D D.u)) :=
  Assembly.assemble_priced hn hc unit ht W ((C.fullPrescription K).withMid M) tab credit
    (buy.withMid M) q ext paid

end Full
end Reservations

#print axioms Reservations.Assembly.assemble_withMid
#print axioms Reservations.Grid.Prescription.comparisons_mono
