import CloudJointWire
import CloudJointPathTests
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Correctness of the path-to-edge test on a finite graph -/
namespace Reservations.Paper.Cable.PathBoard
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Paths.Graphic
set_option maxHeartbeats 230000
set_option maxRecDepth 8000

theorem any_vertex (n : ℕ) (f : ℕ → Bool) :
    (!((List.range n).filter f).isEmpty) = true ↔ ∃ i : Fin n, f i.val = true := by
  rw [Bool.not_eq_true',←Bool.not_eq_true,List.isEmpty_iff]
  constructor
  · intro ne
    obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ ne
    obtain ⟨mem,hit⟩ := List.mem_filter.mp hi
    exact ⟨⟨i,List.mem_range.mp mem⟩,hit⟩
  rintro ⟨i,hit⟩ eq
  have h := List.mem_filter.mpr ⟨List.mem_range.mpr i.isLt,hit⟩
  simp [eq] at h

variable {n : ℕ} {F E : Labels n} {g path : Rows} {w y : Fin n}

theorem endpoint_spec (edges : Records E path) (w : Fin n) :
    endpoint n path w.val = true ↔ ∃ e ∈ E, w ∈ e := by
  rw [endpoint,any_vertex]
  simp only [List.contains_iff_mem,fun z => edges w z]
  constructor
  · rintro ⟨z,h⟩
    exact ⟨s(w,z),h,by simp⟩
  rintro ⟨e,he,hit⟩
  obtain ⟨z,rfl⟩ := Sym2.mem_iff_exists.mp hit
  exact ⟨z,he⟩

theorem search_spec (wf : F ⊆ TSPGap.edgeFinset n) (rep : Records F g) (y w : Fin n) :
    (search n g y.val).contains w.val = true ↔ (edgeGraph F).Reachable y w := by
  rw [List.contains_iff_mem]
  simpa [search,Market.vertices] using prior_connected wf rep (Market.vertices n)
    (by simp [Market.vertices]) y w

theorem reaches_spec (wf : F ⊆ TSPGap.edgeFinset n) (rep : Records F g)
    (edges : Records E path) (y : Fin n) :
    reaches n g path y.val = true ↔
      ∃ e ∈ E, ∃ w ∈ e, (edgeGraph F).Reachable y w := by
  simp only [reaches,any_vertex,Bool.and_eq_true,search_spec wf rep,endpoint_spec edges]
  constructor
  · rintro ⟨w,hit,e,he,hw⟩
    exact ⟨e,he,w,hw,hit⟩
  rintro ⟨e,he,w,hw,hit⟩
  exact ⟨w,hit,e,he,hw⟩

theorem test_spec {on : Board.Wires} {p : Probe} (sz : p.2.1 = n)
    (wf : F ⊆ TSPGap.edgeFinset n) (rep : Records F (beforeLinks on p))
    (edges : Records E p.2.2.2.1) :
    test on p = true ↔ ∃ y : Fin n, y.val ∈ p.2.2.2.2 ∧
      ∃ e ∈ E, ∃ w ∈ e, (edgeGraph F).Reachable y w := by
  simp only [test,sz,any_vertex,Bool.and_eq_true,List.contains_iff_mem,
    reaches_spec wf rep edges]

end Reservations.Paper.Cable.PathBoard
#print axioms Reservations.Paper.Cable.PathBoard.test_spec
