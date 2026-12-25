import Reservations.CloudKruskalSelect
import Reservations.PathTodayTransport

/-! # Retaining the tested directions on a new heavy forest

This is the direction transfer from PathTodayTransport with its
edge-preservation premise restricted to the original trials. The new
basis need not have the same set of intact strings.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J A B : Finset (Piece n)} {U V W : Piece n}
  {H T F : Labels q.final.card} {e p : Label q.final.card}

namespace HeavyDirections
variable (D : q.HeavyDirections J H T) (E : q.HeavyDirections J F T)
structure Transfer : Prop where
  basis : Forest F (q.heavyPool J)
  preserve : q.heavyPool J ∩ q.trialEdges T J ⊆ F
  same : ∀ U, E.tests U = D.tests U
  failed : ∀ e ∈ F ∩ H, E.peer e ∈ E.untested (E.owner e) → e ∉ q.trialEdges T J

theorem transfer_exists (hj : q.relevant J) (h : q.First H J) (t : Forest T (q.blockEdges J))
    (hk : H ⊆ T) (hs : D.Saturated)
    {K : Labels q.final.card} (hK : Forest K (q.heavyPool J))
    (hkeep : q.heavyPool J ∩ q.trialEdges T J ⊆ K) :
    ∃ E : q.HeavyDirections J K T, D.Transfer E := by
  choose! u v hv using fun e he => q.good_end hj.1 (hK.sub (x := e) he) T
  let chooseU := fun e => if e ∈ H then D.owner e else u e
  let chooseV := fun e => if e ∈ H then D.peer e else v e
  have hu (e) (he : e ∈ K) : chooseU e ∈ J ∩ q.ordinary := by
    unfold chooseU
    split
    · exact D.ordinary e ‹_›
    exact (hv e he).1
  have use (e) (he : e ∈ K) : chooseV e ∈ usable R.graph J (chooseU e) := by
    unfold chooseU chooseV
    split
    · exact D.usable_end e ‹_›
    exact (hv e he).2.1
  have actual (e) (he : e ∈ K) : Sym2.map q.U e = s(chooseU e,chooseV e) := by
    unfold chooseU chooseV
    split
    · exact D.actual e ‹_›
    exact (hv e he).2.2.1
  let E : q.HeavyDirections J K T :=
    ⟨chooseU,chooseV,hu,use,actual,D.chosen,D.admissible,fun hc => (hc hj.2.2).elim⟩
  have hc : E.chosen = D.chosen := rfl
  have agree (e) (he : e ∈ H) : E.owner e = D.owner e ∧ E.peer e = D.peer e :=
    ⟨ite_eq_left he,ite_eq_left he⟩
  refine ⟨E,hK,hkeep,?_,?_⟩
  · intro U
    ext V
    rw [tests,tests,mem_inter,mem_inter,hc]
    constructor
    · rintro ⟨hv,hv'⟩
      obtain ⟨e,he,rfl,rfl⟩ := E.held_mem.mp hv
      have hm := tree_fixed_of_pool h.1 t hk (E.full_edge hj.1 t he ⟨_,mem_inter.mpr
        ⟨E.held_mem.mpr ⟨_,he,rfl,rfl⟩,by rw [hc];exact hv'⟩⟩) (hK.sub he)
      obtain ⟨h₁,h₂⟩ := agree _ hm
      exact ⟨D.held_mem.mpr ⟨_,hm,h₁.symm,h₂.symm⟩,hv'⟩
    rintro ⟨hv,hv'⟩
    obtain ⟨e,he,rfl,rfl⟩ := D.held_mem.mp hv
    have htr : e ∈ q.trialEdges T J :=
      mem_filter.mpr ⟨hk he,_,_,D.admissible _ hv',D.actual e he⟩
    have hm := hkeep (mem_inter.mpr ⟨h.1.sub he,htr⟩)
    obtain ⟨h₁,h₂⟩ := agree _ he
    exact ⟨E.held_mem.mpr ⟨_,hm,h₁,h₂⟩,hv'⟩
  intro e he hm ht
  have he' := (mem_inter.mp he).2
  have ho := (mem_sdiff.mp hm).2
  rw [hc,(agree e he').1,(agree e he').2] at ho
  exact ho (hs e he' ht)


end HeavyDirections
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.HeavyDirections.transfer_exists
