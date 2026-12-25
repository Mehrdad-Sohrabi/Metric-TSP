import Reservations.PathNextFlat

/-!
# §6.7. Charging the two missed ends of one long string

The exact flat tariff comparison needs only one copy of each
open-interval loss, including when the two intervals overlap.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.PriceRun
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4200000
set_option maxRecDepth 7600
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)}
  {S : q.PriceSeed} {B : q.BlockTrees}
  (P : PriceRun S B) (A : RegionalDirections B P.tree) (G : Edges n)


include A in
theorem twin_of_ends (hx : x ∈ subtourLP n) (hq : q.Full)
    (g : q.TwoPoles J) (h₁ : (q.strings J).card = 1)
    (h₂ : 2 ≤ (J ∩ q.ordinary).card) (hf : P.failures J = 2)
    (hi : P.innerFailures J = 0) :
    q.Twin (B.heavy J) (q.portion P.tree J) J := by
  have hb := (mem_filter.mp g.rel.1).1
  have h := P.order.priority hx hq J hb
  refine ⟨g,h₁,h₂,h.1,q.portion_forest A.tree hb,B.fixed_on A.extendsFixed hb,?_⟩
  have hz : q.cycles J = 0 := by have := g.rank; omega
  have h₀ := q.cycles_eq g.rel h.1
  have ha := q.pool_count g.rel
  have hv := q.inside_count g.rel.1 h
  have hc := card_sdiff_add_card_inter (B.heavy J) (q.insideLinks J)
  rw [failures] at hf
  refine eq_of_subset_of_card_le ?_ (by omega)
  intro e he
  obtain ⟨hh,hn⟩ := mem_sdiff.mp he
  exact mem_sdiff.mpr ⟨hh,fun hm => not_lt_of_ge hi.le (card_pos.mpr
    ⟨e,mem_sdiff.mpr ⟨mem_inter.mpr ⟨hh,hm⟩,hn⟩⟩)⟩

theorem twin_net (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary) (hsat : A.Saturated)
    (t : q.Twin (B.heavy J) (q.portion P.tree J) J)
    (hi : (q.isolates J).card = 2) (hm : (q.marked J).card = 0)
    (hf : P.failures J = 2) :
    P.blockNet A G J ≤ q.bridgeCreditAt J := by
  have g := t.g
  have hj := g.rel
  have hb := (mem_filter.mp hj.1).1
  have h := B.basis J hb
  have ht : (q.terminals J).card = 4 := by have := g.size; omega
  have hclass := g.components h
  have hdisc := P.discount_count hs hj.1 hj.2.1
  have hd : (P.discounted J).card = 0 := by omega
  have hz := t.zero
  have hz' := q.cycles_eq hj h
  have hbnd : (A.blockBill G J).beyond ≤ (Column.f:ℝ)*2 := by
    have h₀ := (A.blocks J hj.1).not_tried hx hq hj.1 (hsat J hj.1) G
    rw [show (B.heavy J \ q.trialEdges (q.portion P.tree J) J).card = 2 from hf,Nat.cast_ofNat] at h₀
    rw [RegionalDirections.blockBill,dite_eq_left hj.1]
    exact (le_add_of_nonneg_right (mul_nonneg Incidence.paperPolicy.nonneg
      (Nat.cast_nonneg _))).trans h₀
  have hT : 0 ≤ Paths.Global.T ∧ Paths.Global.T*((Column.f:ℝ)*2) ≤ 0.085 ∧
      (1+Paths.Global.T)*((Column.f:ℝ)*2) ≤ 0.418 := by
    norm_num [Paths.Global.T,Paths.Price.T,Column.rho,Column.v,Column.zeta,Column.mu,Column.f]
  have hr : 1-(Column.R:ℝ) ≤ -0.160 := missed_rates.2.1
  have hc₀ : 0 ≤ B.completionCap J := sum_nonneg fun _ _ => q.cap_nn hx _
  have ha := q.direct_nonneg hx hq hj.1
  have hn := q.hard_nn hx J
  have hq' := mul_nonneg qe_nonneg hn
  rcases le_or_gt 0.1 (B.completionCap J) with hc|hc
  · have hs' : q.skipSlots (B.heavy J) J = 0 := by
      rw [skipSlots,ite_eq_left (show 2 ≤ (q.terminals J).card from by omega)]
      have he' := q.skipped_eq_omitted hj.1 h
      rw [poolOmitted,card_sdiff_of_subset h.sub] at he'
      rw [show (q.skippedStrings (B.heavy J) J).card = 0 by omega,Nat.cast_zero]
    have h₀ := min_le_left (P.openCost A G J) (P.countCost A J)
    conv_rhs at h₀ =>
      rw [openCost,gross,credits,B.active_net hj.1 hj.2.1,rankCost,ht,hclass,hi,
        card_eq_zero.mp hm,hd,hs']
    simp only [show (4:ℕ)-2=2 by decide,Nat.cast_one,Nat.cast_zero,Nat.cast_ofNat,
      mul_zero,sum_empty] at h₀
    rw [blockNet]
    linarith only [hc,h₀,hr,ha,hq',hT.2.2,A.unused_nn G hx hq hj.1,B.refund_nn hb,
      mul_le_mul_of_nonneg_left hbnd tariff_values.2.1, q.bridgeCreditAt_nn hx hj.1]

  obtain ⟨U,V,X,Y,a,b,hne,hxy⟩ := t.ends
  obtain ⟨Z,I,u⟩ := a.segment
  obtain ⟨W,K,v⟩ := b.segment
  have h₀ : B.prescribedLoss J ≤ (A.blockBill G J).shared + q.blockLosses J + q.overcharge J -
      (A.blockBill G J).dPlus + ((face x U X-surcharge x X)+(face x V Y-surcharge x Y)) := by
    rw [RegionalDirections.blockBill,dite_eq_left hj.1]
    exact a.prescribed b (A.blocks J hj.1) G hx hq (hsat J hj.1) hf hne
  have h₁ := a.flat_allocated u b v hx hq (hc.trans (by norm_num : (0.1:ℝ)<1)) hne hxy
  have hv := P.blockNet_bound A G (J:=J)
  rw [B.active_net hj.1 hj.2.1,rankCost,ht,hclass,hi,card_eq_zero.mp hm,hd] at hv
  simp only [show (4:ℕ)-2=2 by decide,Nat.cast_one,Nat.cast_zero,Nat.cast_ofNat,
    mul_zero,sum_empty] at hv
  have h₃ := B.refund_nn hb
  rw [BlockTrees.refund] at h₃
  linarith only [h₀,h₁,hv,h₃,ha,hq',mul_le_mul_of_nonneg_left hbnd hT.1]

end Reservations.Bands.Region.Schedule.PriceRun
#print axioms Reservations.Bands.Region.Schedule.PriceRun.twin_net
