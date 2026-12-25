import CloudCoverAddress
import CloudCoverStamp

/-! Raw compilation generates the intended LP constraints, independent
of the order in which the wall options are traversed. -/
noncomputable section
namespace Reservations.Paper.DirectedLP
open Finset Matrix Classical Cover Multi
set_option maxHeartbeats 2250000
set_option maxRecDepth 8000
variable {P D C : Type} {V : P → Type} [Fintype P] [Fintype C] [Fintype D]
  [DecidableEq D] [∀ p, Fintype (V p)] [∀ p, DecidableEq (V p)]
  {S : ∀ p, Finset (Test (V p))} {adj : ∀ p, V p → V p → Prop}
  {arcs : LocalArcs V C} {target : C → Option D}
open SmallCut
variable {n m : ℕ} {e : Coord V C ≃ Fin n} {a : C ≃ Fin m} {A : Roster}
  {u : P → ℕ} {d : D → ℕ} {r : ∀ p, V p → ℕ}

theorem allocation (hd : Function.Injective d) (hr : ∀ p, Function.Injective (r p))
    (hc : ∀ i, ordinal e i = (a i).val)
    (hp : ∀ q, (e (.inr q)).val = position A (token u r q))
    (adj : ∀ p, V p → V p → Prop) (arcs : LocalArcs V C) (target : C → Option D) :
    feasible n ((build (circuit a d target,(agenda a u r adj arcs).flatMap (roll A))).map (row n)) =
      feasible n ((blockRows e adj arcs target).map (row n)) := by
  have physical : directRows a target = directRows (copyAddr e) target := by
    have eq (i : C) : (copyAddr e i).val = (a i).val := hc i
    simp only [directRows,selected,eq]
  have full (p : P) (t : V p) :
      frame (stamp A (parentNode a u r adj arcs p) 0 (r p t+1)) =
        panelRows (adj p) (arcs p) (copyAddr e) none t (pipeAddr e p none t) :=
    stamped_frame hr hc hp p none t
  have wall (p : P) (w t : V p) :
      frame (stamp A (parentNode a u r adj arcs p) (r p w+1) (r p t+1)) =
        panelRows (adj p) (arcs p) (copyAddr e) (some w) t (pipeAddr e p (some w) t) :=
    stamped_frame hr hc hp p (some w) t
  have children (p : P) : (parentNode a u r adj arcs p).2.1 =
      (univ : Finset (V p)).toList.map (fun i => r p i+1) := rfl
  ext v
  simp only [feasible,Set.mem_setOf_eq,build,initial_circuit a hd,physical,blockRows,agenda,roll,
    List.forall_mem_map,List.forall_mem_append,List.forall_mem_flatMap,List.forall_mem_cons,
    Finset.mem_toList,mem_univ,forall_const,children,full,wall,Option.forall]

theorem answer_equiv {solve : Solver} (hs : Exact solve)
    (allTests : ∀ p X, X ∈ S p ↔ X.Valid (adj p))
    (opt : BoundedOptima (instanceSet S arcs target))
    {xs : List ℚ} (h : Front e xs) (nn : 0 ≤ original e xs) {L : List Sparse}
    (eq : feasible n (L.map (row n)) = feasible n ((blockRows e adj arcs target).map (row n))) :
    let x := original e (answer solve n L xs)
    Digits x ∧ TDI.minimizes (instanceSet S arcs target) (original e xs) x := by
  have nn' := integral_nn h nn
  have nonneg : 0 ≤ decode (radix xs.length (ordinal e) (integral e xs)) :=
    fun i => le_trans zero_le_one (radix_positive _ _ nn' i)
  obtain ⟨v,hv⟩ := extended_has_minimum allTests opt nonneg
  have best := (transported adj arcs target h (v ∘ e.symm)).mpr
    (by simpa only [Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id] using hv)
  rw [←eq] at best
  have hs' := hs n (L.map (row n)) (costList n xs) ⟨_,best⟩
  rw [eq] at hs'
  have hz := (transported adj arcs target h _).mp hs'
  obtain ⟨digits,mini⟩ := extended_optimum allTests opt (ordinal_inj e) h.copy nn' hz
  refine ⟨digits,mini.1,fun y hy => ?_⟩
  have raw := mini.2 y hy
  rw [scaled_score h,scaled_score h] at raw
  exact le_of_mul_le_mul_left raw (Nat.cast_pos.mpr (denominator_pos _))

def readCopies (a : C ≃ Fin m) (xs : List ℚ) (i : C) : ℝ := xs.getD (a i).val 0

theorem compute_spec {solve : Solver} (hs : Exact solve)
    (hu : Function.Injective u) (hd : Function.Injective d) (hr : ∀ p, Function.Injective (r p))
    (allTests : ∀ p X, X ∈ S p ↔ X.Valid (adj p))
    (opt : BoundedOptima (instanceSet S arcs target))
    (xs : List ℚ) (a : C ≃ Fin xs.length) (nn : 0 ≤ readCopies a xs) :
    let z := compute solve (schedule a u d r adj arcs target,xs)
    let x := readCopies a z
    Digits x ∧ TDI.minimizes (instanceSet S arcs target) (readCopies a xs) x := by
  obtain ⟨e,hc,hp⟩ := address_equiv a adj arcs hu hr
  have front : Front e xs := by
    refine ⟨fun i => by rw [hc]; exact (a i).isLt,fun q => ?_⟩
    rw [hp]
    exact Nat.le_add_right _ _
  have read (ys : List ℚ) : readCopies a ys = original e ys := by
    funext i
    rw [readCopies,original,hc]
  rw [read] at nn
  dsimp only
  rw [read,read]
  exact answer_equiv hs allTests opt front nn (allocation hd hr hc hp adj arcs target)

end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.compute_spec
