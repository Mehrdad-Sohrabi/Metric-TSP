import Reservations.PathParallelIntact

/-!
# Parallel strings, a restricted pool for the covering-tree comparison

Keep every internal link and every tested link. Also allow every
omitted edge. A failed terminal edge is excluded only at a witness
which has both a test and a chord. No intact string loses an edge.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Exposure
set_option maxHeartbeats 3800000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J A : Finset (Piece n)} {H T : Labels q.final.card}
  {U V S X Z : Piece n} {e : Label q.final.card}

namespace HeavyDirections
variable (D : q.HeavyDirections J H T)

def safe := (q.heavyPool J).filter fun e =>
  e ∈ q.insideLinks J ∨ e ∉ H ∨ D.peer e ∈ D.chosen (D.owner e) ∨
  ¬(D.tests (D.owner e)).Nonempty ∨
  q.neighbors (D.owner e) = usable R.graph J (D.owner e)

theorem safe_inside : q.insideLinks J ⊆ D.safe :=
  fun _ he => mem_filter.mpr ⟨(mem_filter.mp he).1,.inl he⟩

theorem endpoint {i} (hi : i ∈ e) (he : e ∈ H) :
    q.U i = D.owner e ∨ q.U i = D.peer e := by
  have hh : q.U i ∈ Sym2.map q.U e := by
    induction e using Sym2.ind with
    | _ a b =>
      rcases Sym2.mem_iff.mp hi with rfl|rfl <;> simp
  rw [D.actual _ he] at hh
  exact Sym2.mem_iff.mp hh

theorem external (h : H ⊆ q.heavyPool J) (he : e ∈ H) (hi : e ∉ q.insideLinks J) :
    D.peer e ∈ q.terminals J := by
  refine mem_sdiff.mpr ⟨(mem_usable.mp (D.usable_end _ he)).1,?_⟩
  intro ho
  apply hi
  refine mem_filter.mpr ⟨h he,fun i hi => ?_⟩
  rcases D.endpoint hi he with eq|eq
  · exact eq.symm ▸ (mem_inter.mp (D.ordinary _ he)).2
  exact eq.symm ▸ ho

theorem safe_intact (hj : q.relevant J) (ht : (q.terminals J).card = 2)
    (hm : 3 ≤ (q.strings J).card) (ha : A ∈ q.strings J) (hi : q.StringIntact H J A)
    (h : Forest H (q.heavyPool J)) (t : Forest T (q.blockEdges J)) (keeps : H ⊆ T) :
    q.StringIntact D.safe J A := by
  have eq := q.full_in_two hj ht h t keeps
  subst T
  intro e he
  have he' := hi he
  obtain ⟨hp,i,hi',hiA⟩ := mem_filter.mp he
  refine mem_filter.mpr ⟨hp,?_⟩
  by_cases hb : e ∈ q.insideLinks J
  · exact .inl hb
  have hv := D.external h.sub he' hb
  have hu : D.owner e ∈ A := by
    rcases D.endpoint hi' he' with eq|eq
    · exact eq ▸ hiA
    exact ((mem_sdiff.mp hv).2 (eq ▸ (mem_inter.mp (component_sub ha hiA)).2)).elim
  refine .inr (.inr (or_iff_not_imp_left.mpr fun hfail =>
    or_iff_not_imp_left.mpr fun hn => ?_))
  obtain ⟨Y,hy⟩ := not_not.mp hn
  obtain ⟨_,_,Z,a,ta⟩ := q.options_mem.mp (D.tests_sub _ hy)
  have hz := D.usable_end _ he'
  rw [a.full,mem_insert,mem_singleton] at hz
  have heq := hz.resolve_left (fun eq => hfail (eq.symm ▸ (mem_inter.mp hy).2))
  subst Z
  exact q.intact_chordless hj.1 ht hm ha hi h.sub hu hv a ta

end HeavyDirections

theorem parallel_exists_intact (hj : q.relevant J) (ht : (q.terminals J).card = 2)
    (h : Forest H (q.heavyPool J)) (t : Forest T (q.blockEdges J)) (keeps : H ⊆ T) :
    ∃ A ∈ q.strings J, q.StringIntact H J A := by
  have hr := q.rank_excess hj h t keeps
  have zero := q.completion_rank hj.1 hj.2.1 h t keeps
  have hs := skip_eq_cycles hj h
  rw [skipSlots,ite_eq_left ht.ge] at hs
  have he : (q.skippedStrings H J).card = q.cycles J := by exact_mod_cast hs
  by_contra! hn
  have hsub : q.strings J ⊆ q.skippedStrings H J :=
    fun A ha => mem_filter.mpr ⟨ha,hn A ha⟩
  have := card_le_card hsub
  omega

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.HeavyDirections.safe_intact
