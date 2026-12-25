import CloudProjectionCut
import CloudThirdCode
import CloudProjectionTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Reading a linear functional from coordinate words

The output wires may be longer than the dimension of the system since
the book reserves extra coordinates for owners. The unused input wires
are always zero.
-/
noncomputable section
namespace Reservations.Paper.Fair.Search
open Finset Selection Selection.System TSPGap Parity
open scoped Classical
set_option maxHeartbeats 1900000
set_option maxRecDepth 12500
variable {A : Type} [AddCommGroup A] [Module F A] {I J : Type} {D : System I J A}

def wires (D : System I J A) : A →ₗ[F] ℕ → F := LinearMap.pi D.test

theorem decoder (hc : D.Coordinates) :
    ∃ f : (ℕ → F) →ₗ[F] A, ∀ a, f (wires D a) = a := by
  have inj : LinearMap.ker (wires D) = ⊥ := by
    apply bot_unique
    intro x hx
    change x = 0
    by_contra h
    obtain ⟨k,hk⟩ := hc x h
    exact zero_ne_one (((congrFun (LinearMap.mem_ker.mp hx) k).symm).trans hk.2)
  obtain ⟨f,hf⟩ := (wires D).exists_leftInverse_of_injective inj
  exact ⟨f,fun x => DFunLike.congr_fun hf x⟩

theorem wires_query {a : A} (ha : D.Below D.n a) :
    wires D a = ∑ i ∈ (queryAt D D.n a).toFinset, (Pi.single i 1 : ℕ → F) := by
  funext i
  simp only [Finset.sum_apply]
  by_cases h : i ∈ (queryAt D D.n a).toFinset
  · rw [sum_eq_single_of_mem i h (fun j _ he => Pi.single_eq_of_ne (Ne.symm he) _)]
    rw [Pi.single_eq_same]
    exact (query_contains ha i).mp (List.contains_iff_mem.mpr (List.mem_toFinset.mp h))
  rw [sum_eq_zero (fun j hj => Pi.single_eq_of_ne (show i ≠ j from
    fun e => h (e.symm ▸ hj)) _)]
  exact (binary (D.test i a)).resolve_right (fun eq => h
    (List.mem_toFinset.mpr (List.contains_iff_mem.mp ((query_contains ha i).mpr eq))))

theorem wire_expansion (hc : D.Coordinates) (M : A →ₗ[F] A) :
    ∃ f : ℕ → ℕ → F, ∀ x, D.Below D.n x → ∀ i,
      (∑ k ∈ (queryAt D D.n x).toFinset, f i k) = D.test i (M x) := by
  obtain ⟨g,hg⟩ := decoder hc
  refine ⟨fun i k => D.test i (M (g (Pi.single k 1))),fun x hx i => ?_⟩
  rw [← map_sum,← map_sum,← map_sum,← wires_query hx,hg]

def circuit (D : System I J A) (w : ℕ) (f : ℕ → ℕ → F) : A →ₗ[F] (ℕ → F) :=
  LinearMap.pi fun i => if i < w then ∑ k ∈ range D.n, (f i k) • D.test k else 0

theorem circuit_wire {x : A} {w i : ℕ} (hi : i < w) (f : ℕ → ℕ → F) :
    circuit D w f x i = ∑ k ∈ (queryAt D D.n x).toFinset, f i k := by
  simp only [circuit,LinearMap.pi_apply,ite_eq_left hi,LinearMap.sum_apply,
    LinearMap.smul_apply,smul_eq_mul]
  have eq : (queryAt D D.n x).toFinset = (range D.n).filter (fun k => D.test k x = 1) := by
    ext k
    simp [queryAt]
  rw [eq,sum_filter]
  exact sum_congr rfl fun k _ => by
    rcases binary (D.test k x) with e|e <;> simp [e]

theorem circuit_read {x y : A} {w : ℕ} {f : ℕ → ℕ → F}
    (hw : D.n ≤ w) (hy : D.Below D.n y)
    (h : ∀ i < w, (∑ k ∈ (queryAt D D.n x).toFinset, f i k) = D.test i y) :
    circuit D w f x = wires D y := by
  ext i
  by_cases hi : i < w
  · exact (circuit_wire hi f).trans (h i hi)
  simp [circuit,hi,wires,hy i (hw.trans (le_of_not_gt hi))]

end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.wire_expansion
#print axioms Reservations.Paper.Fair.Search.circuit_read
