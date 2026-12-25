import Shift.Tests
import JoinRepairLemma

/-! # Simultaneous restoration for the actual generated tests -/
namespace Reservations.ShiftMachine
open MetricTSP TSPGap Finset Bands
open RecursiveTSP.Pricing hiding Edges

variable {n : ℕ} {c : Prices n} {xs : List ℚ} {d : Bands (realCost c) (edgeVec n xs)}
  {hx : IsHeldKarpFeasible (edgeVec n xs)} {b : Bundle} {m : ℕ}
  {v : Built d hx b}

lemma map_copies {k : ℕ} (f : Fin m ≃ Fin k) (a : Fin m → Sym2 (Fin n))
    (z : Fin k → Sym2 (Fin n)) (h : ∀ i, a i = z (f i)) (S : Finset (Fin m)) :
    copies S a = copies (S.map f.toEmbedding) z := by
  rw [copies,copies,map_val,Multiset.map_map]
  exact congrArg (fun g => S.val.map g) (show a = z ∘ f.toEmbedding from funext h)

lemma all_copies {k : ℕ} (f : Fin m ≃ Fin k) (z : Fin k → Sym2 (Fin n)) :
    copies univ (fun i => z (f i)) = copies univ z := by
  rw [map_copies f _ z (fun _ => rfl)]
  simp

lemma Decoded.missed_eq (t : Decoded v m) (J : Prim.Links n) :
    copies (t.profile.missed J) t.profile.rules.label =
      copies (missed univ v.Q.plan.S J) (chosenLabel v.choice) := by
  rw [map_copies t.idx _ _ t.labels]
  congr 1
  ext j
  rw [mem_map,missed,mem_filter,and_iff_right (mem_univ _)]
  constructor
  · rintro ⟨i,hi,rfl⟩
    have hh := (mem_filter.mp hi).2
    rw [t.allowed] at hh
    exact hh
  · intro h
    refine ⟨t.idx.symm j,mem_filter.mpr ⟨mem_univ _,?_⟩,t.idx.apply_symm_apply j⟩
    rw [t.allowed,t.idx.apply_symm_apply]
    exact h

theorem Decoded.conditions (t : Decoded v m) : Price.Conditions t.profile v.choice.kept := by
  refine ⟨?_,?_,?_,?_⟩
  · intro e he
    have h : e ∈ v.T.val := v.choice.split_tree ▸
      (Multiset.mem_add.mpr (.inl he) : e ∈ v.choice.kept + v.choice.held)
    exact v.greedy.tree.1 e h
  · intro i
    rw [t.labels]
    apply v.Q.plan.no_loop (t.idx i)
    rcases chosen_cases v.choice (t.idx i) with he|he
    · rw [he]
      exact (v.choice.swapped _).elim (fun h => .inr (.inl h.2)) (fun h => .inl h.2)
    · exact .inr (.inr he)
  · intro i
    rw [t.shores]
    exact v.choice.odd _
  · intro J _ _
    rw [t.missed_eq]
    refine v.Q.plan.restore v.choice.K v.choice.R (chosenLabel v.choice) v.choice.swapped ?_ J
    intro i
    rcases chosen_cases v.choice i with h|h
    · exact .inl h
    · exact .inr (h.symm ▸ v.Q.plan.cheap i)

end Reservations.ShiftMachine
