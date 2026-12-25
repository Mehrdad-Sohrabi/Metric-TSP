import Reservations.PathTodayTransport
import Reservations.PathTodayPolesTests

/-!
# Transporting unblocked tests across a new heavy basis
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 3700000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J A : Finset (Piece n)} {U V W X Y Z S : Piece n}
  {H T F : Labels q.final.card} {B : q.BlockTrees}

namespace HeavyDirections
variable (D : q.HeavyDirections J H T) (E : q.HeavyDirections J F T)
theorem poles_swap (g : q.TwoPoles J) (hm : 2 ≤ (q.strings J).card)
    (h : q.First H J) (t : Forest T (q.blockEdges J)) (keeps : H ⊆ T) (s : D.Shift E) :
    D.Swap E := by
  have failed (e) (he : e ∈ F) (hu : E.peer e ∈ E.untested (E.owner e)) :
      e ∉ q.insideLinks J := by
    intro hi
    have hh := q.no_internal_cycle g.rel h hi
    have hc := card_eq_zero.mp (g.no_inner hm h.1 t keeps)
    have hv : e ∈ (H ∩ q.insideLinks J) \ q.trialEdges T J :=
      mem_sdiff.mpr ⟨mem_inter.mpr ⟨hh,hi⟩,s.failed e (mem_inter.mpr ⟨he,hh⟩) hu⟩
    exact notMem_empty _ (hc ▸ hv)
  refine ⟨s.same,?_,?_⟩
  · intro U V hv
    obtain ⟨e,he,rfl,rfl⟩ := E.held_mem.mp (mem_sdiff.mp hv).1
    exact E.external s.basis.sub he (failed e he hv)
  intro U ht hu
  obtain ⟨V,hv⟩ := hu
  obtain ⟨e,he,rfl,rfl⟩ := E.held_mem.mp (mem_sdiff.mp hv).1
  have h₀ := tree_fixed_of_pool h.1 t keeps (E.full_edge g.rel.1 t he ht) (s.basis.sub he)
  have h₁ : e ∈ F ∩ H := mem_inter.mpr ⟨he,h₀⟩
  have hi := failed e he hv
  have hr := (((mem_filter.mp (s.old h₁)).2.resolve_left hi).resolve_left (s.failed e h₁ hv))
  obtain ⟨A,ha,hr⟩ := mem_biUnion.mp hr
  obtain ⟨ha,hA⟩ := q.unbroken_mem.mp ha
  obtain ⟨_,i,hi',hiA⟩ := mem_filter.mp (mem_sdiff.mp hr).1
  have ho := E.external s.basis.sub he hi
  have hu : E.owner e ∈ A := by
    rcases E.endpoint hi' he with eq|eq
    · exact eq ▸ hiA
    exact ((mem_sdiff.mp ho).2 (eq ▸ (mem_inter.mp (component_sub ha hiA)).2)).elim
  obtain ⟨Y,hy⟩ := ht
  obtain ⟨_,_,Z,a,ta⟩ := q.options_mem.mp (E.tests_sub _ hy)
  have hz := E.usable_end _ he
  rw [a.full,mem_insert,mem_singleton] at hz
  have heq := hz.resolve_left (fun eq => (mem_sdiff.mp hv).2 (eq.symm ▸ (mem_inter.mp hy).2))
  subst Z
  exact g.intact_chordless hm ha (show q.StringIntact T J A from fun _ he => keeps (hA he))
    t.sub hu ho a ta

variable (G : Edges n) (M : Finset (Piece n))
theorem poles_one {D : q.HeavyDirections J H T} (hx : x ∈ subtourLP n) (hq : q.Full)
    (g : q.TwoPoles J) (hm : 2 ≤ (q.strings J).card)
    (hs : D.Swap E) (hu : U ∈ J ∩ q.ordinary) :
    testMass x U (E.held U) ≤ E.oneBill G M U := by
  have hj := g.rel.1
  rcases (E.untested U).eq_empty_or_nonempty with h|h
  · rw [← E.held_partition,h,union_empty]
    exact E.one_test G M hx hq hj hu
  have hc := card_le_card (E.held_sub U)
  have h₂ := q.ordinary_degree (mem_filter.mp hj).1 (mem_inter.mp hu).1 (mem_inter.mp hu).2
  have hn : 0 < (E.held U).card := card_pos.mpr (h.mono sdiff_subset)
  rcases (by omega : (E.held U).card = 1 ∨ (E.held U).card = 2) with one|two
  · obtain ⟨V,he⟩ := card_eq_one.mp one
    rw [testMass,he,sum_singleton]
    exact E.one_face G M hx hq hj hu (by rw [he];simp)
  obtain ⟨V,W,hne,he⟩ := card_eq_two.mp two
  refine E.one_clear G M hx hq hj hu ?_ he hne
  rcases (E.tests U).eq_empty_or_nonempty with ht'|ht'
  · have eq := E.held_partition U
    rw [ht',empty_union,he] at eq
    have ha : E.untested U ⊆ q.terminals J := hs.ends U
    rw [eq] at ha
    exact g.sole hm hu (ha (by simp : V ∈ ({V,W} : Finset _)))
      (ha (by simp : W ∈ ({V,W} : Finset _))) ((eq_of_subset_of_card_le
        (E.held_sub U) (by omega)).symm.trans he)
  exact hs.clear U ht' h


theorem poles_positions (g : q.TwoPoles J) (hm : 2 ≤ (q.strings J).card)
    (h : q.First H J) (t : Forest T (q.blockEdges J)) (keeps : H ⊆ T)
    (hs : D.Saturated) (hf : Forest F (q.heavyPool J)) (sw : D.Swap E) :
    (∑ U ∈ J ∩ q.ordinary, ((E.untested U).card:ℝ)) ≤ (q.cycles J:ℝ)+2 := by
  have he := D.count_assigned
  have he' := E.count_assigned
  have hc := h.1.equal_card hf (inter_subset_right.trans ((q.block_sub J).trans q.F_sub))
  simp only [sw.same,← hc] at he'
  have hbound : ((H \ q.trialEdges T J).card:ℝ) ≤ (q.cycles J:ℝ)+2 :=
    by exact_mod_cast g.failed_bound hm h t keeps
  have hu := (D.missed hs).trans hbound
  linarith only [he,he',hu]

theorem poles_debit (G : Edges n) (M : Finset (Piece n))
    (hx : x ∈ subtourLP n) (hq : q.Full)
    (g : q.TwoPoles J) (hm : 2 ≤ (q.strings J).card)
    (h : q.First H J) (t : Forest T (q.blockEdges J)) (keeps : H ⊆ T)
    (hs : D.Saturated) (hf : Forest F (q.heavyPool J)) (sw : D.Swap E) :
    (∑ e ∈ F, (1-q.cap e)) ≤ (∑ U ∈ J ∩ q.ordinary, D.testCharge G U) + q.blockLosses J +
      q.overcharge J - (∑ U ∈ J ∩ q.ordinary, D.bypassShare G M U) +
      (Column.f:ℝ)*((q.cycles J:ℝ)+2) := by
  have hh := sum_le_sum (s := J ∩ q.ordinary) fun _ hu =>
    E.poles_one G M hx hq g hm sw hu
  simp only [oneBill,sum_add_distrib,sum_sub_distrib,← mul_sum] at hh
  have hc := mul_le_mul_of_nonneg_left (D.poles_positions E g hm h t keeps hs hf sw)
    (show 0 ≤ (Column.f:ℝ) from Incidence.paperPolicy.nonneg)
  rw [E.deficit_eq,blockLosses,overcharge]
  have he (U) : E.testCharge G U = D.testCharge G U := by
    simp only [testCharge,weight,blockedCount,testSlot,sw.same]
  have hb (U) : E.bypassShare G M U = D.bypassShare G M U := by
    simp only [bypassShare,sw.same]
  simp only [he,hb] at hh
  linarith only [hh,hc]


end HeavyDirections
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.HeavyDirections.poles_debit
