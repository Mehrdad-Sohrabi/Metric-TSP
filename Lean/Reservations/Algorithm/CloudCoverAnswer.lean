import CloudCoverPrice

/-! Exact specification of the rational LP backend, and the final
reduction from directed cover optimization to one LP job. -/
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
variable {n : ℕ} {e : Coord V C ≃ Fin n} {xs : List ℚ}

def feasible (n : ℕ) (rows : List Record) : Set (Fin n → ℝ) :=
  {v | ∀ q ∈ rows, satisfies v q}

def objective {n : ℕ} (cost : List ℤ) (k : Fin n) : ℝ := cost.getD k.val 0

def atIndex (z : List ℚ) (i : Fin n) : ℝ := z.getD i.val 0

def Exact (solve : Solver) : Prop :=
  ∀ (n : ℕ) (rows : List Record) (cost : List ℤ),
    (∃ v, TDI.minimizes (feasible n rows) (objective cost) v) →
    TDI.minimizes (feasible n rows) (objective cost)
      (atIndex (solve ((n,rows),cost)))

theorem transported (adj : ∀ p, V p → V p → Prop)
    (arcs : LocalArcs V C) (target : C → Option D)
    (h : Front e xs) (v : Fin n → ℝ) :
    TDI.minimizes (feasible n ((blockRows e adj arcs target).map (row n)))
      (objective (costList n xs)) v ↔
    TDI.minimizes (extended adj arcs target)
      (projected (decode (radix xs.length (ordinal e) (integral e xs)))) (v ∘ e) := by
  have score (u : Fin n → ℝ) : objective (costList n xs) ⬝ᵥ u =
      projected (decode (radix xs.length (ordinal e) (integral e xs))) ⬝ᵥ (u ∘ e) :=
    price_formula h u
  constructor
  · intro hv
    refine ⟨(block_iff v e adj arcs target).mp hv.1, fun y hy => ?_⟩
    have back : (y ∘ e.symm) ∘ e = y := by ext i; simp
    have hm := hv.2 (y ∘ e.symm) ((block_iff _ e adj arcs target).mpr (back.symm ▸ hy))
    rwa [score,score,back] at hm
  · intro hv
    refine ⟨(block_iff v e adj arcs target).mpr hv.1, fun y hy => ?_⟩
    rw [score,score]
    exact hv.2 _ ((block_iff y e adj arcs target).mp hy)

theorem answer_correct {solve : Solver} (hs : Exact solve)
    (allTests : ∀ p X, X ∈ S p ↔ X.Valid (adj p))
    (opt : BoundedOptima (instanceSet S arcs target))
    (h : Front e xs) (nn : 0 ≤ original e xs) :
    let z := answer solve n (blockRows e adj arcs target) xs
    let x := original e z
    Digits x ∧ TDI.minimizes (instanceSet S arcs target) (original e xs) x := by
  have nn' := integral_nn h nn
  have nonneg : 0 ≤ decode (radix xs.length (ordinal e) (integral e xs)) :=
    fun i => le_trans zero_le_one (radix_positive _ _ nn' i)
  obtain ⟨v,hv⟩ := extended_has_minimum allTests opt nonneg
  have hs' := hs n ((blockRows e adj arcs target).map (row n)) (costList n xs)
    ⟨v ∘ e.symm,(transported adj arcs target h _).mpr
      (by simpa only [Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id] using hv)⟩
  have hz := (transported adj arcs target h _).mp hs'
  obtain ⟨digits,best⟩ := extended_optimum allTests opt (ordinal_inj e) h.copy nn' hz
  refine ⟨digits,best.1,fun y hy => ?_⟩
  have raw := best.2 y hy
  rw [scaled_score h,scaled_score h] at raw
  exact le_of_mul_le_mul_left raw (Nat.cast_pos.mpr (denominator_pos _))

end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.answer_correct
