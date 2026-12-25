import Reservations.CloudJointSlots

/-! Locality of the initial multiset under deactivation. The quotient
purchase at a row depends only on connectors of larger index. A
stage-zero tree edge crossing a member has strictly larger band. -/
noncomputable section
namespace Reservations.Bands.Schedules.Realized
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Assembly.Discount.Cutoff Incidence Incidence.Plan
set_option maxHeartbeats 1800000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T Q R : Labels n} {i j : Fin L.m} {e : Label n} {X : Piece n}
  {A B : Finset (Fin L.m)} {ext : Fin L.m → Label n} (W : Realized L T)

theorem leftover_valid : W.leftover A ext i ⊆ L.allBills i := by
  intro e he
  unfold leftover at he
  split at he
  · exact (notMem_empty _ he).elim
  exact (W.purchased A ext i).valid (mem_insert_of_mem (mem_insert_of_mem he))

theorem starting_loopless (A : Finset (Fin L.m)) (ext : Fin L.m → Label n)
    (Q : Labels n) : ∀ e ∈ W.starting A ext Q, ¬e.IsDiag := by
  intro e he
  rcases Multiset.mem_add.mp he with h|h
  · exact W.plan.loopless _ (Multiset.mem_toFinset.mp
      (mem_filter.mp (mem_sdiff.mp (mem_val.mp h)).1).1)
  obtain ⟨i,_,hm⟩ := Multiset.mem_sum.mp h
  exact (mem_filter.mp (mem_filter.mp (W.leftover_valid (mem_val.mp hm))).1).2

theorem crossing_stage (hu : X ∈ (L.step i).ends) (he : e ∈ cutEdges X) :
    d.s (L.site i).level < d.band e ∨ i.val < L.stage e := by
  rcases (lt_or_eq_of_le (le_of_not_gt fun gt => (L.end_cell hu).1.no_cut gt he)) with h|h
  · exact .inl h
  refine .inr (L.stage_hit (mem_filter.mpr ⟨mem_univ _,h.symm,?_⟩))
  rcases mem_insert.mp hu with rfl|h'
  · exact mem_union_left _ he
  obtain rfl := mem_singleton.mp h'
  exact mem_union_right _ he

theorem stable_base (hu : X ∈ (L.step i).ends)
    (same : ∀ e, d.s (L.site i).level < d.band e → (e ∈ Q ↔ e ∈ R)) :
    crossings X (W.baseTree \ Q).val = crossings X (W.baseTree \ R).val := by
  have h : ((W.baseTree \ Q).filter fun e => e ∈ cutEdges X) =
      ((W.baseTree \ R).filter fun e => e ∈ cutEdges X) := by
    ext e
    by_cases t : e ∈ W.baseTree
    · by_cases c : e ∈ cutEdges X
      · have gt := (crossing_stage hu c).resolve_right (by
          rw [(mem_filter.mp t).2];exact Nat.not_lt_zero _)
        simp only [mem_filter,mem_sdiff,same e gt]
      simp [c]
    simp [t]
  exact congrArg Finset.card h

theorem starting_stable (hu : X ∈ (L.step i).ends)
    (agree : ∀ j, i < j → (j ∈ A ↔ j ∈ B))
    (same : ∀ e, d.s (L.site i).level < d.band e → (e ∈ Q ↔ e ∈ R))
    (ext : Fin L.m → Label n) :
    crossings X (W.starting A ext Q) = crossings X (W.starting B ext R) := by
  rw [starting,starting,crossings_add',crossings_add',W.stable_base hu same,
    Attachments.Connectors.Family.crossings_sum,Attachments.Connectors.Family.crossings_sum]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rcases lt_or_ge j i with lt|ge
  · have zero (A : Finset (Fin L.m)) : crossings X (W.leftover A ext j).val = 0 := by
      refine SiteValid.crossings_zero ?_
      intro e he cross
      have st : L.stage e = j.val+1 :=
        (mem_filter.mp (W.leftover_valid (mem_val.mp he))).2
      rcases crossing_stage hu cross with b|s
      · rw [(L.stage_spec st).1.1] at b
        exact (not_le_of_gt b) (d.strict_price.monotone ((L.rank lt).elim le_of_lt fun h => h.1.le))
      omega
    rw [zero,zero]
  have eq := (W.order_stable ext (fun k h => agree k (ge.trans_lt h))).2
  rw [leftover,leftover,eq]

end Reservations.Bands.Schedules.Realized
