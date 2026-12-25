import Reservations.SpokeAdvanceMatePrice
import Reservations.SpokeAdvanceMergedDeficit
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! When all contacts of the tested member survive to the final
schedule, the expanded Kruskal prefix suffices to bound its deficit.
The unallocated incidence term provides the larger rate needed for
the reversed orientation. -/
noncomputable section
namespace Reservations.Manuscript.Sparse.Shore
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Assembly Discount.Cutoff Spokes
open Bands.Region.Schedule Grid
set_option maxHeartbeats 2400000
set_option maxRecDepth 9600
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {R : d.Region} {i : Fin L.m} {U V : Piece (n+1)}
  {T : Labels (n+1)} {W : Realized L T} {pay : Fin L.m → ℝ} {e : Label (n+1)}

private theorem full_prefix_parts (hu : U ∈ R.children) (hv : V ∈ R.children) :
    part L (2 * d.s (R.level+1)) U = part L (2 * d.s (R.level+1)) V := by
  obtain ⟨u,us⟩ := R.mem_children.mp hu
  obtain ⟨v,vs⟩ := R.mem_children.mp hv
  have sub : d.F (R.level+1) ⊆ L.lowPrefix (2*d.s (R.level+1)) := by
    intro e he
    obtain ⟨mem,low⟩ := mem_filter.mp he
    have pos := d.positive (R.level+1)
    have cheap := d.band_lt.mpr low
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem,by linarith only [pos,low]⟩,
      .inr (by linarith only [cheap,pos])⟩
  rw [Discount.Cutoff.part,dite_eq_left u.nonempty,Discount.Cutoff.part,dite_eq_left v.nonempty]
  exact congrArg compVerts (SimpleGraph.ConnectedComponent.sound ((R.upper.reach (us u.nonempty.choose_spec)
    (vs v.nonempty.choose_spec)).mono (edgeGraph_mono sub)))


theorem preserved_connector (L : d.Schedules hx) (i : Fin L.m) (hp : L.Principal i) :
    0.519 * (L.localPlan (L.site i)).allocated (L.step i) +
      1.265 * ((L.localPlan (L.site i)).deficit (L.step i) -
        (L.localPlan (L.site i)).allocated (L.step i)) ≤ connectorFund L i := by
  let Q := L.localPlan (L.site i)
  obtain ⟨h0,h⟩ := Q.bounded hx (L.in_plan i)
  have h1 := Grid.sc_le (by decide +kernel : 519/1000 ≤ Column.d - Column.share)
  have h2 := Grid.sc_le (by decide +kernel : 1265/1000 ≤ Column.d - (126/100)*Column.gamma)
  push_cast at h1 h2
  have h3 := Q.primary_deficit hx (L.in_plan i) hp
  have h4 := mul_le_mul_of_nonneg_left h3 SiteRequests.gamma_nn
  rw [connectorFund]
  linarith only [mul_le_mul_of_nonneg_right h1 h0,mul_le_mul_of_nonneg_right h2
    (sub_nonneg.mpr h),h4]

theorem charge_left_rate {r : ℝ} (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (pr : Mate.Tight W pay i) (cap : 0.025 ≤ r)
    (X : L.Anchor i (L.U i) (anchorMass L i)) (Y : L.Anchor i (L.V i) (anchorMass L i))
    (all : L.contactsAt i (L.U i) ⊆ (L.localPlan (L.site i)).final) :
    pay i ≤ 2.68 * (L.adjustedUnit i * (r -
      (L.memberDeficit i + L.contactPremium i (L.U i) X.A + L.contactPremium i (L.V i) Y.A))) := by
  let t := 2 * d.s ((L.site i).level+1)
  have a : Bypass.AllIn L i t (L.U i) (L.U i) := by
    intro A hA
    have h := all hA
    exact ⟨h,full_prefix_parts ((L.localPlan _).final_sub h) (L.U_mem i)⟩
  have hp := (direct_off L pr.1.far.1.2.1).1
  have row : farRemainder L i ≤ 0.062563 - 3.119 * L.memberDeficit i := by
    rw [farRemainder]
    linarith only [Bypass.left_cost a,preserved_connector L i hp,deficit_parts L i hp,partner_nonneg L i,
      (L.localPlan _).primary_deficit hx (L.in_plan i) hp,(L.valid i).2.1,(L.valid i).2.2.2,
      (L.localPlan _).mateDifference_nn (L.in_plan i),savingPair_nonneg L i,Paths.Global.improvement_nn L i]
  have h : farRemainder L i ≤ 2.68 * (1+(Column.u:ℝ)) * (r - L.memberDeficit i) := by
    norm_num [Column.u]
    linarith only [row,cap,L.memberDeficit_nonneg hx i]
  have core := mul_le_mul_of_nonneg_left h (sitePrice_nonneg L i)
  have px := Bypass.anchor_credit (U:=L.U i) hc hT pr.1 (mem_insert_self ..) X
  have py := Bypass.anchor_credit (U:=L.V i) hc hT pr.1 (mem_insert_of_mem (mem_singleton_self _)) Y
  unfold adjustedUnit at px py ⊢
  linarith only [pr.1.due,core,px,py,W.balance_nonneg hc hT i]

theorem charge_right_rate {r : ℝ} (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (pr : Mate.Tight W pay i) (cap : 0.025 ≤ r)
    (X : L.Anchor i (L.U i) (anchorMass L i)) (Y : L.Anchor i (L.V i) (anchorMass L i))
    (all : L.contactsAt i (L.V i) ⊆ (L.localPlan (L.site i)).final) :
    pay i ≤ 2.68 * (L.adjustedUnit i * (r -
      (Rotation.shortfall L i + L.contactPremium i (L.U i) X.A + L.contactPremium i (L.V i) Y.A))) := by
  let t := 2 * d.s ((L.site i).level+1)
  have b : Bypass.AllIn L i t (L.V i) (L.V i) := by
    intro A hA
    have h := all hA
    exact ⟨h,full_prefix_parts ((L.localPlan _).final_sub h) (L.V_mem i)⟩
  have hp := (direct_off L pr.1.far.1.2.1).1
  have row : farRemainder L i ≤ 0.062563 - 3.119 * partnerDeficit L i -
      1.265 * mateDifference x (L.step i) := by
    rw [farRemainder]
    linarith only [Bypass.right_cost b,preserved_connector L i hp,deficit_parts L i hp,
      L.memberDeficit_nonneg hx i,(L.localPlan _).primary_deficit hx (L.in_plan i) hp,
      (L.valid i).2.1,(L.valid i).2.2.2,savingPair_nonneg L i,Paths.Global.improvement_nn L i]
  have h : farRemainder L i - 19.66 * (Column.ds:ℝ) * mateDifference x (L.step i) ≤
      2.68 * (1 + (Column.u:ℝ)) * (r - Rotation.shortfall L i) := by
    norm_num [Rotation.shortfall,Column.ds,Column.rho,Column.u]
    linarith only [row,cap,partner_nonneg L i,(L.localPlan _).mateDifference_nn (L.in_plan i)]
  have core : L.price i * farRemainder L i - 19.66 * Mate.reserveAt L i ≤
      2.68 * (L.adjustedUnit i * (r - Rotation.shortfall L i)) := by
    unfold Mate.reserveAt adjustedUnit
    linarith only [mul_le_mul_of_nonneg_left h (sitePrice_nonneg L i)]
  have px := Mate.anchor (U:=L.U i) hc hT pr.1 (mem_insert_self ..) X
  have py := Mate.anchor (U:=L.V i) hc hT pr.1 (mem_insert_of_mem (mem_singleton_self _)) Y
  linarith only [pr.2,core,px,py,Mate.free hc hT pr.1 X]

theorem charge_left (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (pr : Mate.Tight W pay i) (priced : L.adjustedUnit i * (1+0.025) ≤ Windows.clipped d e)
    (X : L.Anchor i (L.U i) (anchorMass L i)) (Y : L.Anchor i (L.V i) (anchorMass L i))
    (all : L.contactsAt i (L.U i) ⊆ (L.localPlan (L.site i)).final) :
    pay i ≤ 2.68 * (L.adjustedUnit i * (premiumCap L i e -
      (L.memberDeficit i + L.contactPremium i (L.U i) X.A + L.contactPremium i (L.V i) Y.A))) :=
  charge_left_rate hc hT pr
    (premiumCap_ge L i e (by norm_num [Bands.ratio,Column.u,Column.ds,Column.rho]) priced) X Y all

theorem charge_right (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (pr : Mate.Tight W pay i) (priced : L.adjustedUnit i * (1+0.025) ≤ Windows.clipped d e)
    (X : L.Anchor i (L.U i) (anchorMass L i)) (Y : L.Anchor i (L.V i) (anchorMass L i))
    (all : L.contactsAt i (L.V i) ⊆ (L.localPlan (L.site i)).final) :
    pay i ≤ 2.68 * (L.adjustedUnit i * (premiumCap L i e -
      (Rotation.shortfall L i + L.contactPremium i (L.U i) X.A + L.contactPremium i (L.V i) Y.A))) :=
  charge_right_rate hc hT pr
    (premiumCap_ge L i e (by norm_num [Bands.ratio,Column.u,Column.ds,Column.rho]) priced) X Y all

end Reservations.Manuscript.Sparse.Shore
#print axioms Reservations.Manuscript.Sparse.Shore.charge_left
#print axioms Reservations.Manuscript.Sparse.Shore.charge_right
