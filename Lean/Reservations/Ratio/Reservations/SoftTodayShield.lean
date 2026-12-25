import Reservations.SoftTodayPair
import Reservations.PathTodayPressure

/-!
# Free incidence at a parallel string after the exchange

A positive second use would require a missed retained terminal edge on
an intact string. The double bypass then tests it, a contradiction. No
hypothesis about orientation of tied tests or the earlier edges is used.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Exposure
set_option maxHeartbeats 4700000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J A B : Finset (Piece n)}
  {p r u v y z : Piece n} {H T F : Labels q.final.card}
  {D : q.HeavyDirections J H T} {E : q.HeavyDirections J F T}

theorem shielded.terminal (h : q.shielded J u) (ht : 3 ≤ (q.terminals J).card)
    (ha : A ∈ q.strings J) (hu : u ∈ A) (hi : q.StringIntact H J A)
    (hh : Forest H (q.heavyPool J)) (hv : v ∈ q.terminals J)
    (uv : v ∈ usable R.graph J u) : v ∈ q.options H J u := by
  obtain ⟨p,r,C,B,a,b,ne,hc⟩ := h
  have eq := (component_eq ha hu).trans (component_eq a.string hc).symm
  subst C
  have e : (core R.graph J).Adj u v := (mem_usable.mp uv).2
  rcases a.boundary hu (mem_sdiff.mp hv).1 e (a.outside hv) with h|h
  · subst v
    exact a.terminal_test b ne ht hi hh hu e
  subst v
  exact a.flip.terminal_test b.flip ne ht hi hh hu e

namespace HeavyDirections.Shift
variable (s : D.Shift E)
include s

theorem old_failure (hx : x ∈ subtourLP n) (hj : q.relevant J)
    (h : q.First H J) (t : Forest T (q.blockEdges J)) (keep : H ⊆ T)
    (hu : u ∈ J ∩ q.ordinary) (hs : 0 < E.spent u) :
    ∃ e ∈ F ∩ H, E.owner e = u ∧ E.peer e ∈ E.untested u := by
  obtain ⟨h₂,hm⟩ := spent_pos_held hx hu hs
  rcases (E.tests u).eq_empty_or_nonempty with ht|ht
  · have hold := retained_positive hj.1 h.1 hu
    rw [q.neighbor_valence (h.1.sub.trans inter_subset_right)] at hold
    obtain ⟨v,hv⟩ := one_le_card.mp hold
    have he := (mem_filter.mp hv).2
    have ht' : v ∈ E.held u := by
      rw [eq_of_subset_of_card_le (E.held_sub u)
        ((q.ordinary_degree (mem_filter.mp hj.1).1 (mem_inter.mp hu).1 (mem_inter.mp hu).2).le.trans h₂)]
      exact q.indexed_pool_core hj.1 (q.indexed_mono h.1.sub he)
    obtain ⟨e,hef,rfl,rfl⟩ := E.held_mem.mp ht'
    rw [← E.held_partition,ht,empty_union] at ht'
    exact ⟨e,mem_inter.mpr ⟨hef,(E.held_index s.basis.sub hef _).mp he⟩,rfl,ht'⟩
  obtain ⟨v,hv⟩ := hm
  obtain ⟨e,he,rfl,rfl⟩ := E.held_mem.mp (mem_sdiff.mp hv).1
  have old := tree_fixed_of_pool h.1 t keep (E.full_edge hj.1 t he ht) (s.basis.sub he)
  exact ⟨e,mem_inter.mpr ⟨he,old⟩,rfl,hv⟩

theorem shielded_free (hx : x ∈ subtourLP n) (hj : q.relevant J)
    (h : q.First H J) (t : Forest T (q.blockEdges J)) (eq : T = H)
    (three : 3 ≤ (q.terminals J).card)
    (hu : u ∈ J ∩ q.ordinary) (prot : q.shielded J u) : E.spent u ≤ 0 := by
  subst T
  by_contra! hs
  obtain ⟨e,h₁,rfl,hv⟩ := s.old_failure hx hj h t Subset.rfl hu hs
  have he := (mem_inter.mp h₁).1
  have fail := s.failed _ h₁ hv
  have hi : e ∉ q.insideLinks J := by
    intro hi
    have he' := ordinary_flags hj.1 h.1 t Subset.rfl
    have hi' := inner_le_flags hj.1 h.1 t Subset.rfl
    rw [Finset.sdiff_self,card_empty] at he'
    have pos : 0 < (q.innerMiss H H J).card :=
      card_pos.mpr ⟨e,mem_sdiff.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp h₁).2,hi⟩,fail⟩⟩
    omega
  have hr := (((mem_filter.mp (s.old h₁)).2.resolve_left hi).resolve_left fail)
  obtain ⟨C,ha,hr⟩ := mem_biUnion.mp hr
  obtain ⟨ha,hA⟩ := q.unbroken_mem.mp ha
  obtain ⟨_,i,hi',hiA⟩ := mem_filter.mp (mem_sdiff.mp hr).1
  have ho := E.external s.basis.sub he hi
  have own : E.owner e ∈ C := by
    rcases E.endpoint hi' he with eq|eq
    · exact eq ▸ hiA
    exact ((mem_sdiff.mp ho).2 (eq ▸ (mem_inter.mp (component_sub ha hiA)).2)).elim
  have opt := prot.terminal three ha own hA h.1 ho (E.usable_end _ he)
  exact fail (mem_filter.mpr ⟨(mem_inter.mp h₁).2,_,_,opt,E.actual _ he⟩)

end HeavyDirections.Shift
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.HeavyDirections.Shift.shielded_free
