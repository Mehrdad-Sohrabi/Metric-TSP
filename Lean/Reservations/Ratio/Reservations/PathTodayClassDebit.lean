import Reservations.PathTodayClassClear
import Reservations.PathTodayPressure

/-!
# §6.7. Refunding the second incidence whenever there is no chord

Only a site holding two links can need the extra allowance. On a
surviving string a missed link at such a site leads to a terminal.
If the string is intact and its component has two terminals, the
bypass argument proves that all neighbours are usable. The one-site
deficit identity then dispenses with the extra allowance.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.HeavyDirections
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4000000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  {q : Schedule R R.children} {J A K : Finset (Piece n)}
  {H T F : Labels q.final.card} {e : Label q.final.card} {U V W : Piece n}
  {D : q.HeavyDirections J H T} {E : q.HeavyDirections J F T} {C : q.CycleSet J}

theorem Shift.failed_terminal (g : D.Shift E) (hj : q.relevant J) (h : q.First H J)
    (t : Forest T (q.blockEdges J)) (hk : H ⊆ T)
    (hu : U ∈ C.interior) (hv : V ∈ E.untested U) : V ∈ q.terminals J := by
  have hm := E.held_sub U (mem_sdiff.mp hv).1
  obtain ⟨e,he,rfl,rfl⟩ := E.held_mem.mp (mem_sdiff.mp hv).1
  refine E.external g.basis.sub he fun hi => ?_
  have hh := q.no_internal_cycle hj h hi
  have he' : e ∈ q.innerMiss H T J :=
    mem_sdiff.mpr ⟨mem_inter.mpr ⟨hh,hi⟩,g.failed _ (mem_inter.mpr ⟨he,hh⟩) hv⟩
  exact C.no_inner_adj hj.1 h.1 t hk hu hm ((E.held_index g.basis.sub he _).mpr he')

theorem Shift.pair_site (g : D.Shift E) (hx : x ∈ subtourLP n)
    (hj : q.relevant J) (h : q.First H J)
    (t : Forest T (q.blockEdges J)) (hk : H ⊆ T) (ht : 3 ≤ (q.terminals J).card)
    (hu : U ∈ C.interior) (hp : 0 < E.spent U)
    (ha : A ∈ q.unbroken H J) (huA : U ∈ A)
    (hK : K ∈ q.pairClasses H J) (haK : A ⊆ K) :
    q.neighbors U = usable R.graph J U := by
  have hc : q.LocalPair H J K := ⟨hj,h.1,hK,ht⟩
  have hu' := C.in_subset hu
  obtain ⟨hf,hm⟩ := spent_pos_held hx hu' hp
  rcases (E.tests U).eq_empty_or_nonempty with ht'|ht'
  · have hb := q.ordinary_degree (mem_filter.mp hj.1).1 (mem_inter.mp hu').1 (mem_inter.mp hu').2
    have hh := eq_of_subset_of_card_le (E.held_sub U) (hb.le.trans hf)
    have he := E.held_partition U
    rw [ht',empty_union,hh] at he
    obtain ⟨V,W,hne,eq⟩ := card_eq_two.mp hb
    rw [eq] at he
    exact hc.sole hu (haK huA) hu'
      (g.failed_terminal hj h t hk hu (he.symm ▸ mem_insert_self V {W}))
      (g.failed_terminal hj h t hk hu (he.symm ▸ mem_insert_of_mem (mem_singleton_self W))) eq
  obtain ⟨V,hv⟩ := hm
  have hv' := g.failed_terminal hj h t hk hu hv
  obtain ⟨Y,hy⟩ := ht'
  obtain ⟨_,_,Z,a,ta⟩ := q.options_mem.mp (E.tests_sub _ hy)
  have hz := E.held_sub U (mem_sdiff.mp hv).1
  rw [a.full,mem_insert,mem_singleton] at hz
  have he := hz.resolve_left (fun eq => (mem_sdiff.mp hv).2 (eq.symm ▸ (mem_inter.mp hy).2))
  subst Z
  obtain ⟨ha,hA⟩ := q.unbroken_mem.mp ha
  exact hc.intact_chordless haK hu ha
    (show q.StringIntact T J A from fun _ he => hk (hA he)) t.sub huA hv' a ta

def charged (E : q.HeavyDirections J F T) (U : Piece n) :=
  if q.neighbors U = usable R.graph J U then 0 else E.spent U

def chargedTotal (E : q.HeavyDirections J F T) :=
  ∑ U ∈ J ∩ q.ordinary, E.charged U

theorem charged_le_loss (E : q.HeavyDirections J F T) (hx : x ∈ subtourLP n)
    (hj : J ∈ q.cyclic) (hu : U ∈ J ∩ q.ordinary) : E.charged U ≤ q.loss U := by
  unfold charged
  split
  · exact q.loss_nn hx (q.ordinary_final (mem_inter.mp hu).2)
  exact E.spent_le_loss hx hj hu

theorem clear_charge (E : q.HeavyDirections J F T) (G : Edges n) (M : Finset (Piece n))
    (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic) (hu : U ∈ J ∩ q.ordinary)
    (h : q.neighbors U = usable R.graph J U) :
    testMass x U (E.held U) ≤ E.oneBill G M U := by
  rcases (E.untested U).eq_empty_or_nonempty with hm|hm
  · rw [← E.held_partition,hm,union_empty]
    exact E.one_test G M hx hq hj hu
  have hc := card_le_card (E.held_sub U)
  have h₂ := q.ordinary_degree (mem_filter.mp hj).1 (mem_inter.mp hu).1 (mem_inter.mp hu).2
  have hn : 0 < (E.held U).card := card_pos.mpr (hm.mono sdiff_subset)
  rcases (by omega : (E.held U).card = 1 ∨ (E.held U).card = 2) with one|two
  · obtain ⟨V,he⟩ := card_eq_one.mp one
    rw [testMass,he,sum_singleton]
    exact E.one_face G M hx hq hj hu (by rw [he];simp)
  obtain ⟨V,W,hne,he⟩ := card_eq_two.mp two
  exact E.one_clear G M hx hq hj hu h he hne

theorem Shift.reprice_clear (g : D.Shift E) (G : Edges n) (M : Finset (Piece n))
    (hx : x ∈ subtourLP n) (hq : q.Full) (hj : q.relevant J)
    (h : q.First H J) (hs : D.Saturated) :
    (∑ e ∈ F, (1-q.cap e)) ≤ (∑ U ∈ J ∩ q.ordinary, D.testCharge G U) +
      q.blockLosses J + E.chargedTotal + q.overcharge J -
      (∑ U ∈ J ∩ q.ordinary, D.bypassShare G M U) +
      (Column.f:ℝ)*((H \ q.trialEdges T J).card:ℝ) := by
  have hr : (∑ U ∈ J ∩ q.ordinary, ((E.untested U).card:ℝ)) ≤
      ((H \ q.trialEdges T J).card:ℝ) := by
    have he := E.count_assigned
    rw [← h.1.equal_card g.basis (inter_subset_right.trans
      ((q.block_sub J).trans q.F_sub))] at he
    simp only [g.same] at he
    linarith only [he,D.count_assigned,D.missed hs]
  have he (U) : E.testCharge G U = D.testCharge G U := by
    simp only [testCharge,weight,blockedCount,testSlot,g.same]
  have hb (U) : E.bypassShare G M U = D.bypassShare G M U := by
    simp only [bypassShare,g.same]
  have debit (U) (hu : U ∈ J ∩ q.ordinary) :
      testMass x U (E.held U) ≤ D.testCharge G U + q.loss U + E.charged U + q.extra U -
        D.bypassShare G M U + (Column.f:ℝ)*(E.untested U).card := by
    rw [← he,← hb]
    unfold charged
    split
    next hs =>
      have ha := E.clear_charge G M hx hq hj.1 hu hs
      unfold oneBill at ha
      linarith only [ha]
    linarith only [E.held_consumption (fun _ => ∅) (fun _ => ∅) G M hx hq hj.1 hu,
      E.per_untested (fun _ => ∅) (fun _ => ∅) hx hq hj.1 hu]
  have hd := sum_le_sum debit
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum] at hd
  rw [E.deficit_eq,blockLosses,overcharge,chargedTotal]
  linarith only [hd,mul_le_mul_of_nonneg_left hr
    (show (0:ℝ) ≤ Column.f from Incidence.paperPolicy.nonneg)]
end Reservations.Bands.Region.Schedule.HeavyDirections
#print axioms Reservations.Bands.Region.Schedule.HeavyDirections.Shift.pair_site
#print axioms Reservations.Bands.Region.Schedule.HeavyDirections.Shift.reprice_clear
