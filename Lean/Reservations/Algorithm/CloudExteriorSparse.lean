import CloudExteriorLayers
import CloudExteriorListing
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! An executable depth-bounded recursion on the conditional tree
law. Each child has a polynomial list of mutually exclusive states.
An active child takes exactly one state, an inactive child none. -/
namespace Reservations.Exterior.Code
open Finset Trees
set_option maxHeartbeats 1550000
set_option maxRecDepth 8500
variable {n : ℕ} {counter : Counter} {X I : Type} [DecidableEq X]

abbrev Ceiling := Bool × ℚ

def clamp (y : Ceiling) (r : ℚ) := if y.1 then min r y.2 else r

noncomputable def limit (y : Ceiling) : Option ℝ := if y.1 then some (y.2:ℝ) else none

theorem clamp_eq (y : Ceiling) (r : ℚ) :
    (clamp y r:ℝ) = Layers.cap (limit y) (r:ℝ) := by
  rcases y with ⟨_|_,x⟩ <;> simp [clamp,Layers.cap,limit]

structure Terms (X I : Type) where
  states : X → List I
  refine : Event → X → I → Event
  rate : X → Bool → ℚ
  price : X → I → Bool → ℚ

namespace Terms
variable (A : Terms X I)

abbrev Continuation (X : Type) := List X → Event → Ceiling → ℚ

def rectangle (counter : Counter) (n : ℕ) (l : List Pair) (after : Continuation X)
    (K : List X) (E : Event) (y : Ceiling) (u : X) (i : I) (b : Bool) :=
  let F := A.refine E u i
  let t := clamp y (A.price u i b)
  A.rate u b * (max 0 t * F.mass counter n l - after K F (true,t))

def step (counter : Counter) (n : ℕ) (l : List Pair) (after : Continuation X)
    (L : List X) (E : Event) (y : Ceiling) (u : X) :=
  ((A.states u).map fun i =>
    let r := A.rectangle counter n l after (later L u) E y u i
    r true + r false).sum

def run (counter : Counter) (n : ℕ) (l : List Pair) : ℕ → Continuation X
  | 0 => fun _ _ _ => 0
  | k+1 => fun L E y => (L.map (A.step counter n l (run counter n l k) L E y)).sum

open scoped Classical
variable {G : Sample n → Layers.Grid X} {S : List X}

structure Models (G : Sample n → Layers.Grid X) (S : List X) : Prop where
  cover : ∀ T, (G T).covers S
  select : ∀ u ∈ S, ∀ (E : Event) (T : Sample n), E.Holds T → (G T).active u →
    ∃ i, (A.states u).filter (fun i => decide ((A.refine E u i).Holds T)) = [i]
  valid : ∀ u ∈ S, ∀ E i, i ∈ A.states u → ∀ T : Sample n, (A.refine E u i).Holds T →
    E.Holds T ∧ (G T).active u ∧
    (∀ b, (A.price u i b:ℝ) = (G T).price u b) ∧ (∀ b, (A.rate u b:ℝ) = (G T).rate u b)

def Ready (G : Sample n → Layers.Grid X) (L : List X) (E : Event) (y : Ceiling) (k : ℕ) :=
  ∀ T : Sample n, E.Holds T → (G T).valid (limit y) ∧
    (L.toFinset.filter (G T).active).card ≤ k

theorem remaining {p : X → Prop} {L : List X} {u : X} (hu : u ∈ L) (act : p u) :
    ((later L u).toFinset.filter p).card < (L.toFinset.filter p).card := by
  refine card_lt_card ⟨filter_subset_filter _ (fun _ h => List.mem_toFinset.mpr (later_sub L u (List.mem_toFinset.mp h))),?_⟩
  intro incl
  exact later_strict L u (List.mem_toFinset.mp (mem_filter.mp
    (incl (mem_filter.mpr ⟨List.mem_toFinset.mpr hu,act⟩))).1)

variable {A} (h : A.Models G S) {L : List X} {E : Event} {y : Ceiling} {k : ℕ}

include h in
theorem Models.next (sub : L ⊆ S) (ok : Ready G L E y (k+1)) {u : X} (hu : u ∈ L)
    {i : I} (hi : i ∈ A.states u) (b : Bool) :
    Ready G (later L u) (A.refine E u i) (true,clamp y (A.price u i b)) k := by
  intro T ht
  obtain ⟨he,act,price,_⟩ := h.valid u (sub hu) E i hi T ht
  obtain ⟨hy,bound⟩ := ok T he
  refine ⟨?_, Nat.le_of_lt_succ ((remaining hu act).trans_le bound)⟩
  have v := (G T).valid_cap hy (h.cover T u (sub hu) b)
  simpa only [limit,ite_true,clamp_eq,price] using v

theorem empty_integral (G : Layers.Grid X) {L : List X} (z : Option ℝ)
    (h : (L.toFinset.filter G.active).card ≤ 0) : G.integral L z = 0 := by
  have no (u : X) (hu : u ∈ L) : ¬ G.active u := by
    intro yes
    exact (not_lt.mpr h) (card_pos.mpr ⟨u,mem_filter.mpr ⟨List.mem_toFinset.mpr hu,yes⟩⟩)
  have one (t : ℝ) : G.product L t = 1 := by
    apply List.prod_eq_one
    intro x hx
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    simp [Layers.Grid.factor,no u hu]
  simp [Layers.Grid.integral,one]

end Terms
end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.Terms.Models.next
