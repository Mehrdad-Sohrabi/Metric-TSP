import PaperStages

/-!
# Final comparison on the original rational metric

The remaining procedures take the supplied data and the computed shift,
lists and retention agenda. Their output may include rejected lists.
A tour is compared only after the permutation test. The full and skipped
reservation tours and the minimum-tree tour are already compared by bothSolve.
-/
namespace Reservations.Paper
open MetricTSP Turing Turing.MultiTapeTM ShiftMachine Finset
set_option maxHeartbeats 2500000
abbrev Batch := Raw × (RunRecord × Agenda)
abbrev batchEncoding := encPair suppliedEncoding (encPair recordEnc agendaEnc)
abbrev More := Batch → List (List ℕ)
def batch (p : Raw) : Batch := (p,stages 0 p)
def finalists (more : More) (p : Raw) :=
  bothSolve p :: (more (batch p)).filter (Price.accepts (Prim.cities (normalize p.1)))
def answer (more : More) (p : Raw) := choose (normalize p.1) (finalists more p)
section
open ComputableInPolyTime
attribute [local irreducible] encUnary encNat encList encPair stages bothSolve Price.accepts
theorem answer_poly {more : More} (h : ComputableInPolyTime more batchEncoding toursEncoding) :
    ComputableInPolyTime (answer more) suppliedEncoding natEncoding := by
  have hv : ComputableInPolyTime batch suppliedEncoding batchEncoding :=
    ((fst matrixEncoding vectorEncoding).prod (snd matrixEncoding vectorEncoding)).prod (stages_poly 0)
  have hm := normalize_poly.comp (fst matrixEncoding vectorEncoding)
  have ht := filterWith Price.accepts_poly (Prim.cities_poly.comp hm) (h.comp hv)
  exact choose_poly.comp (hm.prod ((ComputableInPolyTime.cons natEncoding).comp (bothSolve_poly.prod ht)))
end

variable {n : ℕ} {c : Prices n} {xs : List ℚ}

attribute [local irreducible] bothSolve stages

theorem finalists_mem (more : More) {t : List ℕ} (ht : IsTour n t)
    (h : t ∈ more (batch (input c,xs))) : t ∈ finalists more (input c,xs) := by
  apply List.mem_cons_of_mem
  rw [List.mem_filter]
  refine ⟨h,?_⟩
  simp only [normalize_input,Prim.cities_correct,Price.accepts_iff,ht]

theorem cheapest (more : More) (hn : 3 ≤ n) (hc : Metric c)
    (hb : IsTour n (bothSolve (input c,xs))) :
    ∃ ht : IsTour n (answer more (input c,xs)),
      cycleCost c ht ≤ cycleCost c hb ∧
      ∀ t ∈ more (batch (input c,xs)), ∀ hv : IsTour n t, cycleCost c ht ≤ cycleCost c hv := by
  obtain ⟨hm,hmin⟩ := choose_min (normalize (input c)) (finalists more (input c,xs))
    (List.cons_ne_nil _ _)
  have ht : IsTour n (answer more (input c,xs)) := by
    change answer more (input c,xs) ∈ finalists more (input c,xs) at hm
    rcases List.mem_cons.mp hm with he|he
    · rw [he]; exact hb
    · have hv := (List.mem_filter.mp he).2
      simp only [normalize_input,Prim.cities_correct,Price.accepts_iff] at hv
      exact hv
  have low : ∀ t ∈ finalists more (input c,xs), ∀ hv : IsTour n t,
      cycleCost c ht ≤ cycleCost c hv := by
    intro t hm hv
    have hle : price (normalize (input c)) (answer more (input c,xs)) ≤
        price (normalize (input c)) t := hmin t hm
    rw [normalize_input,price_correct (getD_instanceList (intMatrix c)) ht,
      price_correct (getD_instanceList (intMatrix c)) hv] at hle
    have hcast := Nat.cast_le (α := ℝ) |>.mpr hle
    rw [tourCost_scaled hn hc ht,tourCost_scaled hn hc hv] at hcast
    exact le_of_mul_le_mul_left hcast (Nat.cast_pos.mpr (multiplier_pos _))
  exact ⟨ht,low _ (List.mem_cons_self ..) hb,fun t h hv => low t (finalists_mem more hv h) hv⟩

end Reservations.Paper
#print axioms Reservations.Paper.answer_poly
#print axioms Reservations.Paper.cheapest
