import Shift.Shores

/-! # Correspondence of all executable test fields with the selected incidence plan -/
namespace Reservations.ShiftMachine
open MetricTSP TSPGap Finset Bands

variable {n : ℕ} {c : Prices n} {xs : List ℚ} {d : Bands (realCost c) (edgeVec n xs)}
  {hx : IsHeldKarpFeasible (edgeVec n xs)} {b : Bundle} {m : ℕ}

structure Decoded (v : Built d hx b) (m : ℕ) where
  idx : Fin m ≃ Fin v.P.m
  profile : Price.TestsAt n m
  raw : tests (input c) b = profile.raw
  labels : ∀ i, profile.rules.label i = chosenLabel v.choice (idx i)
  shores : ∀ i, profile.U i = v.Q.plan.U (idx i)
  allowed : ∀ i, profile.S i = v.Q.plan.S (idx i)

theorem decode_tests (hc : Metric c) (v : Built d hx b) :
    ∃ m, Nonempty (Decoded v m) := by
  let l := indexed b.2.2.1
  let r := l.get
  obtain ⟨f,hf⟩ := enumerate_sites v.table
  have hn (i : Fin l.length) :
      Names (replacement (input c) b.2.2.2 (r i)) (chosenLabel v.choice (f i)) :=
    replacement_names hc v.choice (hf i) (v.reserved _
      ((indexed_spec _).2.1 (List.get_mem l i)) _ (hf i))
  choose a z he hz using fun i => names_ends (hn i)
  let p : Price.TestsAt n l.length :=
    ⟨a,z,fun i => (r i).1.2.2.1.1,fun i => permittedEdges n (r i)⟩
  have hu (i : Fin l.length) : p.U i = v.Q.plan.U (f i) := by
    rw [v.Q.left]
    exact congrArg Region.Step.U (hf i).1.2
  refine ⟨l.length,⟨⟨f,p,?_,hz,hu,fun i => permittedEdges_eq (hf i)⟩⟩⟩
  change l.map (source (input c) b.2.2.2) = List.ofFn p.source
  have hh : source (input c) b.2.2.2 ∘ r = p.source := by
    funext i
    rw [Function.comp_apply,source,normalize_input,Prim.cities_correct,he]
    rfl
  rw [← hh,← List.map_ofFn]
  exact congrArg _ (List.ofFn_get l).symm

end Reservations.ShiftMachine
