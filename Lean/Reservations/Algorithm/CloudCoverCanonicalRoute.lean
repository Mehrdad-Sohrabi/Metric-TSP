import CloudCoverFairAllocation
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Coalesce all ordinary coefficients at the smallest printed
identifier of each nonzero class. Then separate the owner slots.
The two steps need no equality oracle for graph occurrences. -/
noncomputable section
namespace Reservations.Paper.Fair.Search.Routing
open Finset Selection Selection.System Parity
open scoped Classical
set_option maxHeartbeats 1700000
set_option maxRecDepth 8600

variable {I J A : Type} [AddCommGroup A] [Module F A] (D : System I J A)
    [Fintype I] [Fintype J]

def IsFirst (id : I → ℕ) (i : I) :=
  D.raw i ≠ 0 ∧ ∀ j, D.raw j = D.raw i → id i ≤ id j

def charge (id : I → ℕ) (W : A → ℝ) (i : I) :=
  if IsFirst D id i then W (D.raw i) else 0

theorem charged {id : I → ℕ} {W : A → ℝ} {i : I} (hi : charge D id W i ≠ 0) :
    IsFirst D id i := by
  by_contra hn
  exact hi (ite_eq_right hn)

theorem single_charge {id : I → ℕ} (hid : Function.Injective id) (W : A → ℝ) :
    D.Single (charge D id W) := by
  intro i hi j hj he
  exact hid (le_antisymm ((charged D hi).2 j he.symm) ((charged D hj).2 i he))

def isolate (v : I → ℝ) (i : I) :=
  v i - collect D.p (v ∘ D.p) i - collect D.v (v ∘ D.v) i

theorem isolate_eq (v : I → ℝ) :
    D.ordinary (isolate D v) (v ∘ D.p) (v ∘ D.v) = v := by
  funext i
  unfold isolate ordinary
  ring

theorem collect_own {α : Type} [Fintype α] (f : α → I) (v : I → ℝ) (i : I)
    (hi : Function.Injective f) (h : ∃ j, f j = i) :
    collect f (v ∘ f) i = v i := by
  obtain ⟨j,rfl⟩ := h
  simp [collect,hi.eq_iff]

theorem collect_off {α : Type} [Fintype α] (f : α → I) (v : I → ℝ) (i : I)
    (h : ∀ j, f j ≠ i) : collect f (v ∘ f) i = 0 :=
  sum_eq_zero fun j _ => ite_eq_right (h j)

theorem slot_identified (hh : D.Distinct) {j k : J} {b c : Bool}
    (h : D.slot j b = D.slot k c) : j = k ∧ b = c :=
  value_inj hh (congrArg D.raw h)

theorem isolate_off (hh : D.Distinct) (v : I → ℝ) (j : J) (b : Bool) :
    isolate D v (D.slot j b) = 0 := by
  have hp : Function.Injective D.p :=
    fun _ _ h => (slot_identified D (b:=true) (c:=true) hh h).1
  have hq : Function.Injective D.v :=
    fun _ _ h => (slot_identified D (b:=false) (c:=false) hh h).1
  have ne (j k) : D.p j ≠ D.v k :=
    fun h => Bool.false_ne_true (slot_identified D (b:=false) (c:=true) hh h.symm).2
  cases b
  · change isolate D v (D.v j) = 0
    rw [isolate,collect_off _ _ _ (fun k => ne k j),collect_own _ _ _ hq ⟨j,rfl⟩]
    ring
  change isolate D v (D.p j) = 0
  rw [isolate,collect_own _ _ _ hp ⟨j,rfl⟩,collect_off _ _ _ (fun k => (ne j k).symm)]
  ring

theorem isolate_nonzero (v : I → ℝ) {i : I} (h : isolate D v i ≠ 0) : v i ≠ 0 := by
  intro hi
  apply h
  have vanish (f : J → I) : collect f (v ∘ f) i = 0 := by
    apply sum_eq_zero
    intro j _
    split
    next e => exact (congrArg v e).trans hi
    rfl
  rw [isolate,vanish,vanish,hi,sub_zero,sub_zero]

theorem isolate_single {id : I → ℕ} (hid : Function.Injective id) (W : A → ℝ) :
    D.Single (isolate D (charge D id W)) := by
  intro i hi j hj h
  exact single_charge D hid W (isolate_nonzero D _ hi) (isolate_nonzero D _ hj) h

theorem isolate_support (hh : D.Distinct) (g : D.Regular)
    (slots : ∀ j i, D.Top (D.ht j) (D.raw i) → ∃ b, i = D.slot j b)
    (bound : ∀ i, D.Below D.n (D.raw i))
    (id : I → ℕ) (W : A → ℝ) : D.UnmarkedSupport (isolate D (charge D id W)) := by
  intro i hi
  have nz := (charged D (isolate_nonzero D _ hi)).1
  obtain ⟨k,hk⟩ := g.complete _ nz
  refine ⟨k,D.lower_top hk (bound i),hk,?_⟩
  cases ho : D.owner k with
  | none => rfl
  | some j =>
    obtain rfl := (D.owner_eq k j).mp ho
    obtain ⟨b,hb⟩ := slots j i hk
    exact (hi (hb.symm ▸ isolate_off D hh _ j b)).elim

end Reservations.Paper.Fair.Search.Routing
#print axioms Reservations.Paper.Fair.Search.Routing.isolate_support
