import CloudCoverCompressionMoments
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Repeated elimination terminates with at most one more state
than the number of Boolean observations and keeps all moments. -/
namespace Reservations.Paper.Fair.Search.Reduce
open Turing Turing.MultiTapeTM ComputableInPolyTime Flex DirectedLP Finset
set_option maxHeartbeats 1300000
set_option maxRecDepth 8400

variable {d : Direction} {n : ℕ} {L : Table}

theorem trace_from {k : ℕ} {x : TaggedSeed} (h : x ∈ (step d n)^[k] L) :
    ∃ y ∈ L, x.1.1 = y.1.1 ∧ x.2 = y.2 := by
  induction k generalizing x with
  | zero => exact ⟨x,h,rfl,rfl⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at h
    obtain ⟨z,hz,he,hf⟩ := step_from h
    obtain ⟨y,hy,ha,hb⟩ := ih hz
    exact ⟨y,hy,he.trans ha,hf.trans hb⟩

theorem trace_valid (hv : valid n L = true) (k : ℕ) :
    valid n ((step d n)^[k] L) = true := by
  apply (valid_iff _ _).mpr
  intro x hx
  obtain ⟨_,hy,_,h⟩ := trace_from hx
  rw [h]; exact (valid_iff _ _).mp hv _ hy

theorem trace_length (k : ℕ) : ((step d n)^[k] L).length ≤ L.length := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (step_length _ _ _).trans ih

theorem short (hd : DirectionExact d) (n : ℕ) (L : Table) :
    (run d n L).length ≤ n+1 := by
  suffices ∀ k, ((step d n)^[k] L).length ≤ max (n+1) (L.length-k) by
    simpa [run] using this L.length
  intro k
  induction k with
  | zero => exact le_max_right _ _
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    let M := (step d n)^[k] L
    change M.length ≤ _ at ih
    change (step d n M).length ≤ _
    by_cases h : n+1 < M.length
    · by_cases hv : valid n M = true
      · have := (drop_one hd hv h).1
        omega
      rw [step,ite_eq_right hv]
      exact Nat.zero_le _
    exact (step_length _ _ _).trans (le_trans (le_of_not_gt h) (le_max_left _ _))

theorem trace_preserved (hd : DirectionExact d) (hv : valid n L = true) (k : ℕ) :
    preserved L ((step d n)^[k] L) n := by
  induction k with
  | zero => exact preserved_refl _ _
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    apply ih.trans
    have h := trace_valid (d:=d) hv k
    by_cases lt : n+1 < ((step d n)^[k] L).length
    · exact (drop_one hd h lt).2
    rw [step,ite_eq_left h,ite_eq_right lt]
    exact preserved_refl _ _

theorem tally_total (L : Table) : mass (L.map Prod.fst) = tally L (fun _ => true) := by
  simp [mass,tally,Function.comp_def]

theorem tally_moment (L : Table) (t : Seed → ℕ → Bool) (i : ℕ)
    (h : ∀ x ∈ L, x.2.getD i false = t x.1.1 i) :
    moment t i (L.map Prod.fst) = tally L (fun v => v.getD i false) := by
  simp only [moment,tally,List.map_map,Function.comp_def]
  congr 1
  exact List.map_congr_left fun x hx => by simp only [h x hx]

theorem compress_exact (hd : DirectionExact d) : CompressionExact (compress d) := by
  constructor
  · intro n L; rw [compress,List.length_map]; exact short hd _ _
  · intro n L y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    obtain ⟨z,hz,he,_⟩ := trace_from hx
    exact ⟨z,hz,he⟩
  intro n L t hv ht
  obtain ⟨a,ha,he,hs⟩ := trace_preserved hd ((valid_iff _ _).mpr hv) L.length
  refine ⟨a,ha,?_,?_⟩
  · rw [compress,tally_total,tally_total]; exact he
  intro i hi
  have ok (x) (hx : x ∈ run d n L) : x.2.getD i false = t x.1.1 i := by
    obtain ⟨z,hz,hf,hg⟩ := trace_from hx
    rw [hg,hf]; exact ht z hz i hi
  rw [compress,tally_moment _ t i ok,tally_moment _ t i (fun x hx => ht x hx i hi)]
  exact hs _ hi

end Reservations.Paper.Fair.Search.Reduce
#print axioms Reservations.Paper.Fair.Search.Reduce.compress_exact
