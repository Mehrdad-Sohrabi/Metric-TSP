import Reservations.PathTodayActiveStrings

/-!
# §6.7. Terminal contacts and missing tests

When a nonisolated terminal receives a further tree link, the usual
flag bound has one unit of slack. The estimate on interior misses gains
two units. Both counts apply before considering the price of the link.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Exposure
set_option maxHeartbeats 3500000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  (q : Schedule R R.children) {J A K : Finset (Piece n)}
  {U V W X Y Z : Piece n} {H T : Labels q.final.card}

def terminalContacts (H T : Labels q.final.card) (J) :=
  (q.terminals J).filter fun U => 1 ≤ q.valence H U ∧ q.valence H U < q.valence T U

theorem terminalContacts_sub (J : Finset (Piece n)) :
    q.terminalContacts H T J ⊆ q.terminals J := filter_subset _ _

theorem contact_flags (hj : J ∈ q.cyclic) (h : Forest H (q.heavyPool J))
    (t : Forest T (q.blockEdges J)) (hk : H ⊆ T) (hu : U ∈ J) :
    (q.flags H T U).card + 2*(if U ∈ q.ordinary then q.valence H U else 1) +
      (if U ∈ q.terminalContacts H T J then 1 else 0) ≤ 2*q.valence T U := by
  by_cases hc : U ∈ q.terminalContacts H T J
  · obtain ⟨ht,h₁,h₂⟩ := mem_filter.mp hc
    rw [ite_eq_left hc,ite_eq_right (mem_sdiff.mp ht).2,flags]
    split
    · change q.valence H U + _ + _ ≤ _
      omega
    rw [card_empty]
    omega
  rw [ite_eq_right hc,add_zero]
  exact q.flag_valence hj h t hk hu

theorem fewer_tests_missed (hj : q.relevant J) (h : q.First H J)
    (t : Forest T (q.blockEdges J)) (hk : H ⊆ T) :
    (H \ q.trialEdges T J).card + (q.terminalContacts H T J).card ≤
      2*((q.terminals J).card-2+q.cycles J) := by
  have he := (card_le_card (q.missed_flags hj.1 h.1 t hk)).trans card_biUnion_le
  have hs : q.terminalContacts H T J ⊆ J := (q.terminalContacts_sub J).trans (q.terminal_sub J)
  have hh := sum_le_sum (s:=J) fun U hu => q.contact_flags hj.1 h.1 t hk hu
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,q.flag_total h.1,← mul_sum,q.valence_sum t.sub,
    ← card_filter,filter_mem_eq_inter,inter_eq_right.mpr hs] at hh
  have ht := q.basis_card (mem_filter.mp hj.1).1 t
  have ci := q.inside_count hj.1 h
  have co : (q.terminals J).card + (J ∩ q.ordinary).card = J.card :=
    card_sdiff_add_card_inter ..
  have hK := card_sdiff_add_card_eq_card hk
  have hr := q.rank_excess hj h.1 t hk
  have := q.rim_two hj
  omega

theorem contact_incidence (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J))
    (ht : Forest T (q.blockEdges J)) (hk : H ⊆ T) :
    (∑ U ∈ q.terminals J, q.valence H U) + (q.isolates J).card +
      (q.terminalContacts H T J).card ≤ ∑ U ∈ q.terminals J, q.valence T U := by
  have h₀ (A : Finset (Piece n)) (h : A ⊆ q.terminals J) : A.card =
      ∑ U ∈ q.terminals J, if U ∈ A then 1 else 0 := by
    rw [← card_filter,filter_mem_eq_inter,inter_eq_right.mpr h]
  rw [h₀ (q.isolates J) (filter_subset _ _),h₀ _ (q.terminalContacts_sub J),
    ← sum_add_distrib,← sum_add_distrib]
  refine sum_le_sum fun U hu => ?_
  by_cases h : U ∈ q.isolates J
  · have hz : q.valence H U = 0 := by
      rw [q.neighbor_valence (hh.sub.trans inter_subset_right),card_eq_zero]
      refine eq_empty_iff_forall_notMem.mpr fun V hv => ?_
      exact q.isolated_out hj hh.sub
        (mem_filter.mpr ⟨(mem_sdiff.mp hu).1,V,(mem_filter.mp hv).2⟩) h
    have hn : U ∉ q.terminalContacts H T J := fun h => by
      have hp := (mem_filter.mp h).2.1
      omega
    rw [ite_eq_left h,ite_eq_right hn,hz,zero_add,add_zero]
    exact q.tree_positive hj ht (mem_sdiff.mp hu).1
  rw [ite_eq_right h,add_zero]
  split
  next hc => exact (mem_filter.mp hc).2.2
  exact card_le_card (q.linksAt_mono hk U)

theorem fewer_inner_missed (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J))
    (ht : Forest T (q.blockEdges J)) (hk : H ⊆ T) :
    (q.innerMiss H T J).card + 2*(q.terminalContacts H T J).card + 2*(q.isolates J).card ≤
      4*(T \ H).card := by
  have hi := q.contact_incidence hj hh ht hk
  have hJ := q.valence_sum ht.sub
  have hH := q.valence_sum (hh.sub.trans inter_subset_right)
  rw [← sum_inter_add_sum_sdiff _ q.ordinary,← terminals] at hJ hH
  have hF := sum_le_sum (s:= J ∩ q.ordinary) (fun U hu => by
    have h := q.flag_valence hj hh ht hk (mem_inter.mp hu).1
    rw [ite_eq_left (mem_inter.mp hu).2] at h
    exact h)
  rw [sum_add_distrib,← mul_sum,← mul_sum] at hF
  have := card_sdiff_add_card_eq_card hk
  have hI := inner_le_flags hj hh ht hk
  omega

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.fewer_tests_missed
#print axioms Reservations.Bands.Region.Schedule.fewer_inner_missed
