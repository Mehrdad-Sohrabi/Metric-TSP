import Reservations.PathNextTips

/-!
# §6.7. Paying two missed links at distinct ordinary owners

Sum the test ledger with each failed edge's own unused increment.
The maximum capped completion pays half of each owner's star.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 3400000
set_option maxRecDepth 7600
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J I : Finset (Piece n)} {U V W X Y Z C : Piece n}
  {H T : Labels q.final.card} {e : Label q.final.card}


variable {f : Label q.final.card} {K : Finset (Piece n)}
namespace ArrowMiss
variable (a : q.ArrowMiss H T J e U X)
include a

theorem absent (D : q.HeavyDirections J H T) : X ∉ D.tests U := by
  intro h
  obtain ⟨h,hc⟩ := mem_inter.mp h
  obtain ⟨g,hg,hu,hx⟩ := D.held_mem.mp h
  rw [← hu,← hx] at hc
  have eq : g = e := Sym2.map.injective q.U_inj (by rw [D.actual g hg,hu,hx,a.labelEq])
  exact (mem_sdiff.mp a.edge).2 (eq ▸ D.tested_edge a.b.keeps hg hc)

theorem one_site (D : q.HeavyDirections J H T) (G : Edges n) (M : Finset (Piece n))
    (hx : x ∈ subtourLP n) (hq : q.Full) (hv : V ∈ J ∩ q.ordinary) :
    testMass x V (D.tests V) + (if V = U then surcharge x X else 0) ≤
      D.testCharge G V + q.loss V + q.extra V - D.bypassShare G M V := by
  have hj := a.b.g.rel.1
  have hc : (∑ Z ∈ D.tests V, surcharge x Z) +
      (if V = U then surcharge x X else 0) ≤ q.extra V := by
    have hh := q.extra_le hj (mem_inter.mp hv).1 (mem_inter.mp hv).2
    have hs : D.tests V ⊆ usable R.graph J V := inter_subset_left.trans (D.held_sub _)
    by_cases he : V = U
    · subst V
      rw [ite_eq_left rfl,add_comm,← sum_insert (a.absent D)]
      exact (sum_le_sum_of_subset_of_nonneg (insert_subset a.usable_link hs)
        (fun _ _ _ => surcharge_nn _)).trans hh
    rw [ite_eq_right he,add_zero]
    exact (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => surcharge_nn _)).trans hh
  have h₀ := q.loss_nn hx (q.ordinary_final (mem_inter.mp hv).2)
  have hs : D.testSlot V ≤ 1 := by rw [HeavyDirections.testSlot];split <;> norm_num
  linarith only [hc,D.test_debit G M hx hq hj hv,mul_le_mul_of_nonneg_right hs h₀]


variable (b : q.ArrowMiss H T J f V Y)
include b


theorem missed (h : (H \ q.trialEdges T J).card = 2) (hne : e ≠ f) :
    (∑ e ∈ H \ q.trialEdges T J, (1-q.cap e)) = face x U X + face x V Y := by
  have heq : ({e,f} : Finset _) = H \ q.trialEdges T J := by
    refine eq_of_subset_of_card_le (insert_subset a.edge (singleton_subset_iff.mpr b.edge)) ?_
    rw [card_pair hne,h]
  rw [← heq,sum_pair hne,cap,cap,q.oriented_mass a.labelEq,q.oriented_mass b.labelEq]
  rfl

theorem prescribed (B : q.OrientedBlock J H T) (G : Edges n)
    (hx : x ∈ subtourLP n) (hq : q.Full) (hs : B.dirs.Saturated)
    (h : (H \ q.trialEdges T J).card = 2) (hne : U ≠ V) (hef : e ≠ f) :
    (∑ e ∈ H, (1-q.cap e)) ≤ (B.bill G).shared + q.blockLosses J + q.overcharge J -
      (B.bill G).dPlus + ((face x U X - surcharge x X) + (face x V Y - surcharge x Y)) := by
  have step (W) (hw : W ∈ J ∩ q.ordinary) :
      testMass x W (B.dirs.tests W) + (if W = U then surcharge x X else 0) +
      (if W = V then surcharge x Y else 0) ≤ B.dirs.testCharge G W + q.loss W +
        q.extra W - B.dirs.bypassShare G B.bypass W := by
    by_cases he : W = V
    · subst W
      rw [ite_eq_right hne.symm,add_zero]
      exact b.one_site B.dirs G B.bypass hx hq hw
    rw [ite_eq_right he,add_zero]
    exact a.one_site B.dirs G B.bypass hx hq hw
  have hh := sum_le_sum step
  rw [sum_add_distrib,sum_add_distrib,sum_ite_eq',ite_eq_left a.owner,
    sum_ite_eq',ite_eq_left b.owner,B.dirs.tested_loss a.b.keeps hs,
    sum_sub_distrib (s:=J ∩ q.ordinary),sum_add_distrib,sum_add_distrib] at hh
  rw [B.shared_total G hx a.b.g.rel.1,blockLosses,overcharge,
    ← sum_inter_add_sum_sdiff H (q.trialEdges T J),a.missed b h hef]
  simp only [OrientedBlock.bill]
  linarith only [hh]


theorem losses (hx : x ∈ subtourLP n) (hne : U ≠ V) (s : q.TwinSegment J U X Z I) :
    q.loss U + q.loss V + (∑ C ∈ I, q.loss C) ≤ q.hardLoss J := by
  have hu : U ∉ insert V I := fun h => (mem_insert.mp h).elim hne s.left
  rw [q.hard_eq a.b.g.rel,blockLosses,add_assoc,← sum_insert (b.not_inside a s),← sum_insert hu]
  exact sum_le_sum_of_subset_of_nonneg (insert_subset a.owner (insert_subset b.owner s.inside))
    (fun _ h _ => q.loss_nn hx (q.ordinary_final (mem_inter.mp h).2))

theorem two_arrows {B : q.BlockTrees} (hx : x ∈ subtourLP n) (hq : q.Full)
    (hc : B.completionCap J < 1) (hne : U ≠ V) :
    (face x U X-surcharge x X)+(face x V Y-surcharge x Y)+
      Paths.Global.T*((Column.f:ℝ)*2) ≤
      2*((Column.R:ℝ)-1) + B.completionCap J + q.hardLoss J + q.bridgeCreditAt J := by
  obtain ⟨Z,I,s,hs⟩ := a.segment
  obtain ⟨W,K,t,ht⟩ := b.segment
  have hu : q.isolateMass J U ≤ B.completionCap J :=
    isolate_star_covered hx a.b.g.rel.1 a.owner hc
  have hv : q.isolateMass J V ≤ B.completionCap J :=
    isolate_star_covered hx a.b.g.rel.1 b.owner hc
  linarith only [a.flat_allocate s hs hx hq,b.flat_allocate t ht hx hq,
    a.debit_sum s b t hx hne,a.losses b hx hne s,b.losses a hx hne.symm t,hu,hv]

end ArrowMiss
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.ArrowMiss.two_arrows
