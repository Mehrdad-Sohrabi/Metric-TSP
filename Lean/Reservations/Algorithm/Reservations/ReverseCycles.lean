import Reservations.PrintedRatio
import Reservations.RatioScope

/-!
# Reading the ratio bound as a cyclic permutation guarantee

Every Hamiltonian walk yields a cyclic permutation of exactly the same cost.
Consequently the all-size ratio bound at any fixed positive factor is equivalent
to an existential cyclic order for each rational input. Existence alone gives
no running-time bound or uniform algorithm.
-/

noncomputable section
namespace Reservations.Public
open TSPGap Finset RecursiveTSP

variable {n : ℕ}

private theorem pathSum (c : Vec n) {k : ℕ} (f : Fin (k+1) → Fin n) :
    listCost c (List.ofFn f) = ∑ i : Fin k, c s(f i.castSucc, f i.succ) := by
  induction k with
  | zero => simp [List.ofFn_succ]
  | succ k ih =>
    rw [List.ofFn_succ, Fin.sum_univ_succ]
    have t := ih (fun i => f i.succ)
    rw [List.ofFn_succ] at t ⊢
    rw [listCost_cons_cons, t]
    rfl

private theorem list_equiv (l : List (Fin n)) (len : l.length = n) (nd : l.Nodup) :
    ∃ σ : Equiv.Perm (Fin n), List.ofFn σ = l := by
  have h : ∃ g : Fin n → Fin n, List.ofFn g = l :=
    Eq.mp (congrArg (fun k => ∃ g : Fin k → Fin n, List.ofFn g = l) len)
      ⟨l.get,List.ofFn_get l⟩
  obtain ⟨g,eg⟩ := h
  have ig : Function.Injective g := List.nodup_ofFn.mp (eg.symm ▸ nd)
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp ig),eg⟩

/-- Preserve the exact cost and the starting vertex when reading the vertices of a walk. -/
theorem cyclic_of_walk (c : Vec n) {v : Fin n} (w : (⊤ : SimpleGraph (Fin n)).Walk v v)
    (hw : w.IsHamiltonianCycle) :
    ∃ σ : Equiv.Perm (Fin n),
      tourCost c w = ∑ i : Fin n, c s(σ i,σ (finRotate n i)) := by
  cases n with
  | zero => exact Fin.elim0 v
  | succ k =>
    have len : w.support.tail.length = k+1 := by
      simp [List.length_tail, w.length_support, hw.length_eq]
    obtain ⟨ρ,hr⟩ := list_equiv w.support.tail len hw.isCycle.support_nodup
    let σ := (finRotate (k+1)).symm.trans ρ
    have rot (i : Fin (k+1)) : σ (finRotate (k+1) i) = ρ i := by simp [σ]
    have h0 : σ 0 = v := by
      have hl : (v :: List.ofFn ρ).getLast? = some v := by
        rw [hr,w.cons_tail_support,List.getLast?_eq_getLast_of_ne_nil w.support_ne_nil,
          w.getLast_support]
      rw [List.ofFn_succ',List.concat_eq_append] at hl
      have last : ρ (Fin.last k) = v := by
        rw [←List.cons_append,List.getLast?_append] at hl
        simpa using hl
      rw [← finRotate_last,rot,last]
    let f : Fin (k+1+1) → Fin (k+1) := Fin.cons v (fun i => ρ i)
    have supp : List.ofFn f = w.support := by
      rw [List.ofFn_succ]
      simp only [f, Fin.cons_zero, Fin.cons_succ]
      rw [hr,w.cons_tail_support]
    refine ⟨σ, ?_⟩
    rw [tourCost, sum_edges_eq_listCost, ← supp, pathSum]
    refine sum_congr rfl ?_
    intro i _
    have left : f i.castSucc = σ i := by
      refine Fin.cases ?_ (fun j => ?_) i
      · exact h0.symm
      · rw [Fin.castSucc_succ]
        simp only [f, Fin.cons_succ]
        exact (rot j.castSucc).symm.trans (congrArg σ (finRotate_of_lt j.isLt))
    rw [left,rot]
    simp only [f, Fin.cons_succ]

theorem tour_iff_cyclic (hn : 3 ≤ n) (c : Vec n) (b : ℝ) :
    TourAt c b ↔ ∃ σ : Equiv.Perm (Fin n),
      (∑ i : Fin n, c s(σ i,σ (finRotate n i))) ≤ b := by
  constructor
  · rintro ⟨v,w,hw,h⟩
    obtain ⟨σ,cost⟩ := cyclic_of_walk c w hw
    exact ⟨σ,cost.symm.trans_le h⟩
  · rintro ⟨σ,h⟩
    exact tour_of_cyclic hn σ h

/-- A reader may check the real supremum statement or the rational permutation
guarantee. For positive r these two propositions are equivalent. -/
theorem ratio_iff_rational_cycles {r : ℝ} (hr : 0 < r) :
    integralityRatio Set.univ ≤ r ↔ ∀ n : ℕ, 3 ≤ n → OnRational n r := by
  refine ⟨?_,ratio_from_cycles hr⟩
  intro bound n hn d hd _diag tri x hx _rx
  let c : Vec n := fun e => (d e : ℝ)
  have hc : IsMetric c := by
    refine ⟨fun e => Rat.cast_nonneg.mpr (hd e), ?_⟩
    intro i j k
    unfold c
    exact_mod_cast tri i j k
  exact (tour_iff_cyclic hn c _).mp ((Review.ratio_iff_all r hr).mp bound hn c x hc hx)

/-- At the stronger unrounded factor, sizes up to 9,956 are already settled. -/
theorem ratio_iff_large :
    integralityRatio Set.univ ≤ uniform ↔
      ∀ n : ℕ, 9957 ≤ n → OnRational n (3/2 - 4350669/43317200000) := by
  constructor
  · intro bound n hn
    rw [←uniform_eq]
    exact (ratio_iff_rational_cycles uniform_pos).mp bound n (by omega)
  · intro large
    apply Review.ratio_iff.mpr
    intro n hn c x hc hx
    by_cases small : n ≤ 9956
    · exact small_uniform hn hc hx small
    rw [uniform_eq]
    exact real_tour_of_rational_cycles hn (large n (by omega)) hc hx

end Reservations.Public

#print axioms Reservations.Public.cyclic_of_walk
#print axioms Reservations.Public.ratio_iff_rational_cycles
#print axioms Reservations.Public.ratio_iff_large
