import Reservations.SoftTodayTrials
import Reservations.SoftTodayTips
import Reservations.PathMarkParity

/-!
# Degree and actual failures

Every terminal of core degree at least three that is clear of completion
links contributes a distinct successful test outside the interior links.
In a spanning heavy basis every such terminal is clear. If there is a
mark, the degree sum forces at least two such terminals.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Exposure
set_option maxHeartbeats 4200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J D : Finset (Piece n)}
  {H T : Labels q.final.card} {p : Piece n}

def largeEnds (q : Schedule R R.children) (J : Finset (Piece n)) :=
  (q.terminals J).filter fun p => 3 ≤ (usable R.graph J p).card

theorem mark_large (q : Schedule R R.children) (J) : q.marked J ⊆ q.largeEnds J :=
  fun _ hp => mem_filter.mpr ⟨q.mark_terminal_base J hp,(mem_filter.mp hp).2.2.2.1.ge⟩

theorem largeEnd_degree (hj : J ∈ q.cyclic) (hp : p ∈ J) (hn : p ∉ q.largeEnds J) :
    (usable R.graph J p).card = 2 := by
  by_cases ho : p ∈ q.ordinary
  · exact q.ordinary_degree (mem_filter.mp hj).1 hp ho
  have hm : (usable R.graph J p).card < 3 :=
    lt_of_not_ge fun h => hn (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hp,ho⟩,h⟩)
  have := (mem_filter.mp hj).2.two hp
  omega

theorem two_large_ends (hj : J ∈ q.cyclic) (hm : (q.marked J).Nonempty) :
    2 ≤ (q.largeEnds J).card := by
  obtain ⟨p,hp⟩ := hm
  have hp' := q.mark_large _ hp
  have pj := (mem_filter.mp hp).1
  by_contra! no
  have eq : q.largeEnds J = {p} := eq_singleton_iff_unique_mem.mpr ⟨hp',
    fun _ h => card_le_one.mp (by omega : (q.largeEnds J).card ≤ 1) _ h _ hp'⟩
  have sub : q.allCore J ⊆ q.blockEdges J := filter_subset _ _
  have degree (v) (hv : v ∈ J) :
      q.valence (q.allCore J) v = (usable R.graph J v).card := by
    rw [q.neighbor_valence sub,q.neighbors_allCore (mem_filter.mp hj).1 hv]
  have de : (∑ v ∈ J.erase p, q.valence (q.allCore J) v) = (J.erase p).card * 2 := by
    rw [sum_congr rfl (g:=fun _ => (2:ℕ)) (by
      intro v hv
      rw [degree _ (mem_erase.mp hv).2]
      exact largeEnd_degree hj (mem_erase.mp hv).2 (by simpa [eq] using (mem_erase.mp hv).1)),
      sum_const,smul_eq_mul]
  have ht := q.valence_sum sub
  rw [← add_sum_erase _ _ pj,degree _ pj,(mem_filter.mp hp).2.2.2.1,de] at ht
  omega

theorem terminal_count (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J))
    (ht : Forest T (q.blockEdges J)) (hn : 2 ≤ (q.terminals J).card)
    (sub : D ⊆ q.largeEnds J) (clean : ∀ p ∈ D, q.clearAt H T J p) :
    (H \ q.trialEdges T J).card + D.card ≤ (q.denseEdges H T J).card := by
  have doc (p) (hp : p ∈ D) :=
    terminal_trial hj hh ht hn (mem_filter.mp (sub hp)).1 (mem_filter.mp (sub hp)).2 (clean _ hp)
  obtain ⟨i,hi⟩ := q.blocks.nonempty (mem_filter.mp hj).1
  obtain ⟨j,_⟩ := q.U_onto (q.blocks.sub _ (mem_filter.mp hj).1 hi)
  have : Nonempty (Label q.final.card) := ⟨s(j,j)⟩
  choose! pick paid using doc
  have inj : Set.InjOn pick D := by
    intro p hp v hv eq
    have he := (paid v hv).2
    rw [← eq] at he
    exact (paid _ hp).2.unique he (mem_filter.mp (sub hp)).1
  have note (e) (he : e ∈ D.image pick) : e ∈ q.denseEdges H T J ∧ e ∈ q.trialEdges T J := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    have ha := (paid _ hp).2.mem (mem_filter.mp (sub hp)).1
    exact ⟨mem_filter.mpr ⟨(paid _ hp).1,.inl (mem_sdiff.mp (mem_inter.mp ha).1).2⟩,
      (mem_inter.mp ha).2⟩
  have hd : Disjoint (H \ q.trialEdges T J) (D.image pick) :=
    disjoint_left.mpr fun e he hm => (mem_sdiff.mp he).2 (note _ hm).2
  have hs : (H \ q.trialEdges T J) ∪ D.image pick ⊆ q.denseEdges H T J :=
    union_subset (fun _ he => mem_filter.mpr ⟨(mem_sdiff.mp he).1,.inr (mem_sdiff.mp he).2⟩)
      (fun _ he => (note _ he).1)
  have h := card_le_card hs
  rwa [card_union_of_disjoint hd,card_image_of_injOn inj] at h

theorem largeEnd_successes (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J))
    (ht : Forest H (q.blockEdges J)) (hn : 2 ≤ (q.terminals J).card) :
    (H \ q.trialEdges H J).card + (q.largeEnds J).card ≤ (q.denseEdges H H J).card :=
  terminal_count hj hh ht hn Subset.rfl
    (fun _ _ _ pi => ⟨pi,fun _ ij => q.indexed_pool_core hj (q.indexed_mono hh.sub ij)⟩)

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.terminal_count
#print axioms Reservations.Bands.Region.Schedule.largeEnd_successes
