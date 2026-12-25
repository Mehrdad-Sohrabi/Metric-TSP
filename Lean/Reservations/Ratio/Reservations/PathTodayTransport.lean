import Reservations.PathTodayExchange
import Reservations.PathTriadContacts
import Reservations.PathContactFlags
import Reservations.PathValenceCredit

/-!
# §6.7. Keeping the tests while replacing terminal links

After exchanging the ends of the skipped strings, retain the witnesses
and directions of every old test. A new edge cannot meet a tested owner
at its ordinary endpoint since that owner was full in the path tree.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph Paths.Graphic
set_option maxHeartbeats 3400000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  {q : Schedule R R.children} {J A : Finset (Piece n)}
  {H T F : Labels q.final.card} {e p : Label q.final.card} {U V : Piece n}

def remainingLinks (q : Schedule R R.children) (H T : Labels q.final.card) (J) :=
  q.retainedRims H J ∪ q.innerMiss H T J

theorem remainingLinks_count (hj : q.relevant J) (h : q.First H J)
    (t : Forest T (q.blockEdges J)) (hk : H ⊆ T) :
    (q.remainingLinks H T J).card + q.cycles J ≤ (q.denseEdges H T J).card := by
  have hr := q.retainedRims_bound hj H
  rw [q.unbroken_count hj h.1 t hk] at hr
  rw [dense_exact hj h t hk,remainingLinks]
  have h₀ := card_union_le (q.retainedRims H J) (q.innerMiss H T J)
  omega

namespace HeavyDirections
variable (D : q.HeavyDirections J H T) (E : q.HeavyDirections J F T)

theorem held_index (hf : F ⊆ q.heavyPool J) (he : e ∈ F)
    (K : Labels q.final.card) :
    (q.indexed K).Adj (E.owner e) (E.peer e) ↔ e ∈ K := by
  constructor
  · rintro ⟨i,j,hi,hj,hij⟩
    have eq : e = s(i,j) := by
      apply Sym2.map.injective q.U_inj
      rw [E.actual e he,← hi,← hj]
      rfl
    exact eq.symm ▸ (edgeGraph_adj.mp hij).1
  intro hk
  have hh := E.actual e he
  induction e using Sym2.ind with
  | _ i j =>
    have hi := q.indexed_adj.mpr (edgeGraph_adj.mpr ⟨hk,(q.pool_ends (hf he)).1⟩)
    change s(q.U i,q.U j) = s(E.owner s(i,j),E.peer s(i,j)) at hh
    rcases Sym2.eq_iff.mp hh with h|h
    · rw [← h.1,← h.2]; exact hi
    rw [← h.1,← h.2]; exact hi.symm

structure Shift : Prop where
  basis : Forest F (q.heavyPool J)
  preserve : q.pinnedLinks H T J ⊆ F
  old : F ∩ H ⊆ q.pinnedLinks H T J
  same : ∀ U, E.tests U = D.tests U
  failed : ∀ e ∈ F ∩ H, E.peer e ∈ E.untested (E.owner e) → e ∉ q.trialEdges T J

theorem shift_exists (hj : q.relevant J) (h : q.First H J) (t : Forest T (q.blockEdges J))
    (hk : H ⊆ T) (hs : D.Saturated) :
    ∃ F, ∃ E : q.HeavyDirections J F T, D.Shift E := by
  obtain ⟨K,hK,hkeep,hold⟩ := q.exchange_skipped hj h T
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
  refine ⟨K,E,hK,hkeep,hold,?_,?_⟩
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
    have hm := hkeep (mem_filter.mpr ⟨he,.inr (.inl htr)⟩)
    obtain ⟨h₁,h₂⟩ := agree _ he
    exact ⟨E.held_mem.mpr ⟨_,hm,h₁,h₂⟩,hv'⟩
  intro e he hm ht
  have he' := (mem_inter.mp he).2
  have ho := (mem_sdiff.mp hm).2
  rw [hc,(agree e he').1,(agree e he').2] at ho
  exact ho (hs e he' ht)

def sharedEnds (H : Labels q.final.card) (U : Piece n) :=
  (E.held U).filter fun V => (q.indexed (q.remainingLinks H T J)).Adj U V

theorem sharedEnds_count (hf : F ⊆ q.heavyPool J) (H : Labels q.final.card) :
    (∑ U ∈ J ∩ q.ordinary, ((E.sharedEnds H U).card:ℝ)) ≤ (q.remainingLinks H T J).card := by
  have h := E.sum_held (fun U V => if (q.indexed (q.remainingLinks H T J)).Adj U V
    then (1:ℝ) else 0)
  simp only [← sum_filter,sum_const,nsmul_eq_mul,mul_one] at h
  unfold sharedEnds
  rw [h]
  refine Nat.cast_le.mpr (card_le_card (fun e he => ?_))
  obtain ⟨he,h⟩ := mem_filter.mp he
  exact (E.held_index hf he _).mp h

namespace Shift
variable {D E}

theorem missed_old (g : D.Shift E) (he : e ∈ F ∩ H)
    (hm : E.peer e ∈ E.untested (E.owner e)) : e ∈ q.remainingLinks H T J := by
  rcases (mem_filter.mp (g.old he)).2 with hi|ht|hr
  · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp he).2,hi⟩,
      g.failed _ he hm⟩)
  · exact (g.failed _ he hm ht).elim
  exact mem_union_left _ hr

theorem missed_end (g : D.Shift E) (hv : V ∈ E.untested U) (ho : (q.indexed H).Adj U V) :
    V ∈ E.sharedEnds H U := by
  have hm := (mem_sdiff.mp hv).1
  refine mem_filter.mpr ⟨hm,?_⟩
  obtain ⟨e,he,rfl,rfl⟩ := E.held_mem.mp hm
  have he' := (E.held_index g.basis.sub he H).mp ho
  exact (E.held_index g.basis.sub he _).mpr (g.missed_old (mem_inter.mpr ⟨he,he'⟩) hv)

theorem shared_pos (g : D.Shift E) (hj : q.relevant J) (h : q.First H J)
    (t : Forest T (q.blockEdges J)) (hk : H ⊆ T) (hu : U ∈ J ∩ q.ordinary)
    (h₂ : 2 ≤ (E.held U).card) (hm : (E.untested U).Nonempty) :
    1 ≤ (E.sharedEnds H U).card := by
  apply one_le_card.mpr
  rcases (E.tests U).eq_empty_or_nonempty with ht|ht
  · have hold := retained_positive hj.1 h.1 hu
    rw [q.neighbor_valence (h.1.sub.trans inter_subset_right)] at hold
    obtain ⟨V,hv⟩ := one_le_card.mp hold
    have he := (mem_filter.mp hv).2
    have ht' : V ∈ E.held U := by
      rw [eq_of_subset_of_card_le (E.held_sub U)
        ((q.ordinary_degree (mem_filter.mp hj.1).1 (mem_inter.mp hu).1 (mem_inter.mp hu).2).le.trans h₂)]
      exact q.indexed_pool_core hj.1 (q.indexed_mono h.1.sub he)
    rw [← E.held_partition,ht,empty_union] at ht'
    exact ⟨_,g.missed_end ht' he⟩
  obtain ⟨V,hv⟩ := hm
  obtain ⟨e,he,rfl,rfl⟩ := E.held_mem.mp (mem_sdiff.mp hv).1
  have old := tree_fixed_of_pool h.1 t hk (E.full_edge hj.1 t he ht) (g.basis.sub he)
  exact ⟨_,g.missed_end hv ((E.held_index g.basis.sub he _).mpr old)⟩

end Shift
end HeavyDirections
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.HeavyDirections.shift_exists
#print axioms Reservations.Bands.Region.Schedule.HeavyDirections.Shift.shared_pos
