import Reservations.PathTriadSpan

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
theorem triad_transport (g : q.Triad J) (hm₀ : 2 ≤ (q.strings J).card)
    (h : q.First H J) (t : Forest T (q.blockEdges J)) (keeps : H ⊆ T)
    (hs : D.Saturated) (hf : Forest F (q.heavyPool J)) (hk : H ∩ D.safe ⊆ F) (hsafe : F ⊆ D.safe)
    (hc : E.chosen = D.chosen)
    (agree : ∀ e ∈ H ∩ F, E.owner e = D.owner e ∧ E.peer e = D.peer e) :
    D.Swap E := by
  have eq {e} (he : e ∈ F) (he' : e ∈ T) : e ∈ H := tree_fixed_of_pool h.1 t keeps he' (hf.sub he)
  have same (U) : E.tests U = D.tests U := by
    ext V
    rw [tests,tests,mem_inter,mem_inter,hc]
    constructor
    · rintro ⟨hv,hv'⟩
      obtain ⟨e,he,rfl,rfl⟩ := E.held_mem.mp hv
      have hm : e ∈ H := by
        apply eq he
        exact E.full_edge g.rel.1 t he ⟨_,mem_inter.mpr
          ⟨E.held_mem.mpr ⟨_,he,rfl,rfl⟩,by rw [hc];exact hv'⟩⟩
      obtain ⟨h₁,h₂⟩ := agree _ (mem_inter.mpr ⟨hm,he⟩)
      exact ⟨D.held_mem.mpr ⟨_,hm,h₁.symm,h₂.symm⟩,hv'⟩
    rintro ⟨hv,hv'⟩
    obtain ⟨e,he,rfl,rfl⟩ := D.held_mem.mp hv
    have hm := hk (mem_inter.mpr ⟨he,mem_filter.mpr ⟨h.1.sub he,.inr (.inr (.inl hv'))⟩⟩)
    obtain ⟨h₁,h₂⟩ := agree _ (mem_inter.mpr ⟨he,hm⟩)
    exact ⟨E.held_mem.mpr ⟨_,hm,h₁,h₂⟩,hv'⟩
  have failed (e) (he : e ∈ F) (hm : e ∈ H) (hn : E.peer e ∉ E.chosen (E.owner e)) :
      e ∉ q.insideLinks J ∧ D.peer e ∉ D.chosen (D.owner e) := by
    obtain ⟨h₁,h₂⟩ := agree _ (mem_inter.mpr ⟨hm,he⟩)
    rw [hc,h₁,h₂] at hn
    refine ⟨fun hi => ?_,hn⟩
    have hc := card_eq_zero.mp (g.no_inner hm₀ h.1 t keeps)
    have hv : e ∈ q.innerMiss H T J :=
      mem_sdiff.mpr ⟨mem_inter.mpr ⟨hm,hi⟩,fun hh => hn (hs e hm hh)⟩
    exact notMem_empty _ (hc ▸ hv)
  refine ⟨same,?_,?_⟩
  · intro U V hv
    obtain ⟨hv,hn⟩ := mem_sdiff.mp hv
    obtain ⟨e,he,rfl,rfl⟩ := E.held_mem.mp hv
    exact E.external hf.sub he fun hi => (failed _ he (q.no_internal_cycle g.rel h hi) hn).1 hi
  intro U hu hU
  obtain ⟨V,hv⟩ := hU
  obtain ⟨hv,hn⟩ := mem_sdiff.mp hv
  obtain ⟨e,he,rfl,rfl⟩ := E.held_mem.mp hv
  have hm : e ∈ H := eq he (E.full_edge g.rel.1 t he hu)
  obtain ⟨hi,hn'⟩ := failed e he hm hn
  have h₁ := (agree _ (mem_inter.mpr ⟨hm,he⟩)).1
  rw [same,h₁] at hu
  rw [h₁]
  exact ((((mem_filter.mp (hsafe he)).2.resolve_left hi).resolve_left
    (not_not.mpr hm)).resolve_left hn').resolve_left (not_not.mpr hu)

theorem triad_swap (g : q.Triad J) (hm₀ : 2 ≤ (q.strings J).card)
    (h : q.First H J) (t : Forest T (q.blockEdges J)) (keeps : H ⊆ T)
    (hs : D.Saturated) (hf : Forest F (q.heavyPool J)) (hk : H ∩ D.safe ⊆ F)
    (hsafe : F ⊆ D.safe) : ∃ E : q.HeavyDirections J F T, D.Swap E := by
  choose! u v hv using fun e he => q.good_end g.rel.1 (hf.sub (x := e) he) T
  let chooseU := fun e => if e ∈ H then D.owner e else u e
  let chooseV := fun e => if e ∈ H then D.peer e else v e
  have hu (e) (he : e ∈ F) : chooseU e ∈ J ∩ q.ordinary := by
    unfold chooseU
    split
    · exact D.ordinary e ‹_›
    exact (hv e he).1
  have use (e) (he : e ∈ F) : chooseV e ∈ usable R.graph J (chooseU e) := by
    unfold chooseU chooseV
    split
    · exact D.usable_end e ‹_›
    exact (hv e he).2.1
  have actual (e) (he : e ∈ F) : Sym2.map q.U e = s(chooseU e,chooseV e) := by
    unfold chooseU chooseV
    split
    · exact D.actual e ‹_›
    exact (hv e he).2.2.1
  let E : q.HeavyDirections J F T :=
    ⟨chooseU,chooseV,hu,use,actual,D.chosen,D.admissible,fun hc => (hc g.rel.2.2).elim⟩
  refine ⟨E,D.triad_transport E g hm₀ h t keeps hs hf hk hsafe rfl ?_⟩
  exact fun e he => ⟨ite_eq_left (mem_inter.mp he).1,ite_eq_left (mem_inter.mp he).1⟩

variable (G : Edges n) (M : Finset (Piece n))
theorem triad_one {D : q.HeavyDirections J H T} (hx : x ∈ subtourLP n) (hq : q.Full)
    (g : q.Triad J) (hm : 2 ≤ (q.strings J).card)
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


end HeavyDirections

end Reservations.Bands.Region.Schedule
