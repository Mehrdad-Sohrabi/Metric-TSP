import Reservations.PathParallelSpan

/-!
# Transporting the original test directions through the exchange

Every new edge is assigned at a terminal end of a skipped string.
It cannot be charged to a witness already testing an edge there.
The repaired directions keep the original tests exactly.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.HeavyDirections
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Exposure
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J A : Finset (Piece n)} {H T F : Labels q.final.card}
  {U V : Piece n} {e : Label q.final.card}
  (D : q.HeavyDirections J H T) (E : q.HeavyDirections J F T)

structure Swap : Prop where
  same : ∀ U, E.tests U = D.tests U
  ends : ∀ U, E.untested U ⊆ q.terminals J
  clear : ∀ U, (E.tests U).Nonempty → (E.untested U).Nonempty →
    q.neighbors U = usable R.graph J U

theorem full_edge (hj : J ∈ q.cyclic) (t : Forest T (q.blockEdges J))
    (he : e ∈ F) (hu : (E.tests (E.owner e)).Nonempty) :
    e ∈ T := by
  obtain ⟨V,hv⟩ := hu
  obtain ⟨_,_,W,a,_⟩ := q.options_mem.mp (E.tests_sub _ hv)
  have hn := E.usable_end e he
  have hc := q.block_spanning (mem_filter.mp hj).1 t
  have adj : (q.indexed T).Adj (E.owner e) (E.peer e) := by
    rw [a.full,mem_insert,mem_singleton] at hn
    rcases hn with eq|eq
    · rw [eq]
      exact a.flip.matched hc
    rw [eq]
    exact a.matched hc
  obtain ⟨i,j,hi,hj',he'⟩ := adj
  have eq : e = s(i,j) := by
    apply Sym2.map.injective q.U_inj
    rw [E.actual _ he,← hi,← hj']
    rfl
  exact eq.symm ▸ (edgeGraph_adj.mp he').1

theorem transport (hj : q.relevant J) (ht : (q.terminals J).card = 2)
    (h : q.First H J) (t : Forest T (q.blockEdges J)) (keeps : H ⊆ T)
    (hs : D.Saturated) (hf : Forest F (q.heavyPool J)) (hk : H ∩ D.safe ⊆ F) (hsafe : F ⊆ D.safe)
    (hc : E.chosen = D.chosen)
    (agree : ∀ e ∈ H ∩ F, E.owner e = D.owner e ∧ E.peer e = D.peer e) :
    D.Swap E := by
  have eq := q.full_in_two hj ht h.1 t keeps
  have same (U) : E.tests U = D.tests U := by
    ext V
    rw [tests,tests,mem_inter,mem_inter,hc]
    constructor
    · rintro ⟨hv,hv'⟩
      obtain ⟨e,he,rfl,rfl⟩ := E.held_mem.mp hv
      have hm : e ∈ H := by
        rw [← eq]
        exact E.full_edge hj.1 t he ⟨_,mem_inter.mpr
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
    obtain ⟨i,hi,hi',_⟩ := q.two_failure hj ht h.1 t keeps
      (mem_sdiff.mpr ⟨hm,fun hh => hn (hs e hm hh)⟩)
    exact ⟨fun h' => (mem_sdiff.mp hi').2 ((mem_filter.mp h').2 i hi),hn⟩
  refine ⟨same,?_,?_⟩
  · intro U V hv
    obtain ⟨hv,hn⟩ := mem_sdiff.mp hv
    obtain ⟨e,he,rfl,rfl⟩ := E.held_mem.mp hv
    exact E.external hf.sub he fun hi => (failed _ he (q.no_internal_cycle hj h hi) hn).1 hi
  intro U hu hU
  obtain ⟨V,hv⟩ := hU
  obtain ⟨hv,hn⟩ := mem_sdiff.mp hv
  obtain ⟨e,he,rfl,rfl⟩ := E.held_mem.mp hv
  have hm : e ∈ H := eq ▸ E.full_edge hj.1 t he hu
  obtain ⟨hi,hn'⟩ := failed e he hm hn
  have h₁ := (agree _ (mem_inter.mpr ⟨hm,he⟩)).1
  rw [same,h₁] at hu
  rw [h₁]
  exact ((((mem_filter.mp (hsafe he)).2.resolve_left hi).resolve_left
    (not_not.mpr hm)).resolve_left hn').resolve_left (not_not.mpr hu)

theorem swap_exists (hj : q.relevant J) (ht : (q.terminals J).card = 2)
    (h : q.First H J) (t : Forest T (q.blockEdges J)) (keeps : H ⊆ T)
    (hs : D.Saturated) (hf : Forest F (q.heavyPool J)) (hk : H ∩ D.safe ⊆ F)
    (hsafe : F ⊆ D.safe) : ∃ E : q.HeavyDirections J F T, D.Swap E := by
  choose! u v hv using fun e he => q.good_end hj.1 (hf.sub (x := e) he) T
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
    ⟨chooseU,chooseV,hu,use,actual,D.chosen,D.admissible,fun hc => (hc hj.2.2).elim⟩
  refine ⟨E,D.transport E hj ht h t keeps hs hf hk hsafe rfl ?_⟩
  exact fun e he => ⟨ite_eq_left (mem_inter.mp he).1,ite_eq_left (mem_inter.mp he).1⟩

end Reservations.Bands.Region.Schedule.HeavyDirections
#print axioms Reservations.Bands.Region.Schedule.HeavyDirections.swap_exists
