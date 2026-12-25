import CloudCoverTests
import CloudCoverGeometry

/-! Projecting a finite list of transportation constraints onto the
original cover. A level with k children uses (k+1)k³ new variables. -/
noncomputable section
namespace Reservations.Paper.DirectedLP
open Finset Matrix Classical Cover Multi
set_option maxHeartbeats 2250000
set_option maxRecDepth 8000
variable {P D C : Type} {V : P → Type} [Fintype P] [Fintype C] [Fintype D]
  [DecidableEq D] [∀ p, Fintype (V p)] [∀ p, DecidableEq (V p)]
  {S : ∀ p, Finset (Test (V p))} {adj : ∀ p, V p → V p → Prop}
  {arcs : LocalArcs V C} {target : C → Option D}

abbrev Pipe (V : P → Type) := Σ p, Option (V p) × V p × V p × V p

abbrev Coord (V : P → Type) (C : Type) := C ⊕ Pipe V

def physical (v : Coord V C → ℝ) (i : C) := v (.inl i)

def extended (adj : ∀ p, V p → V p → Prop) (arcs : LocalArcs V C)
    (target : C → Option D) : Set (Coord V C → ℝ) :=
  {v | 0 ≤ physical v ∧
    (∀ d : D, 1 ≤ ∑ i, (if target i = some d then (1:ℝ) else 0) * physical v i) ∧
    (∀ p (w : Option (V p)) t, Feeds (adj p) (arcs p) (physical v) w t
      (fun i j => v (.inr ⟨p,w,t,i,j⟩)))}

def instanceSet (S : ∀ p, Finset (Test (V p))) (arcs : LocalArcs V C)
    (target : C → Option D) :=
  TDI.cover (Multi.incidence S arcs target) (Multi.demand S)

theorem physical_iff (allTests : ∀ p X, X ∈ S p ↔ X.Valid (adj p)) (x : C → ℝ) :
    x ∈ instanceSet S arcs target ↔
      ∃ v ∈ extended adj arcs target, physical v = x := by
  constructor
  · intro h
    have walls (p) : CoversLocal (adj p) (arcs p) x := by
      intro X hX
      exact h.2 (.inl ⟨p,X,(allTests p X).mpr hX⟩)
    choose f hf using fun p => (covers_iff_feeds h.1).mp (walls p)
    let v : Coord V C → ℝ := Sum.elim x fun idx =>
      f idx.1 idx.2.1 idx.2.2.1 idx.2.2.2.1 idx.2.2.2.2
    exact ⟨v,⟨h.1,fun d => h.2 (.inr d),hf⟩,rfl⟩
  rintro ⟨v,hv,rfl⟩
  refine ⟨hv.1,?_⟩
  rintro (⟨p,X,hX⟩ | d)
  · have walls := (covers_iff_feeds (adj:=adj p) (arcs:=arcs p) hv.1).mpr
      (fun w t => ⟨_,hv.2.2 p w t⟩)
    exact walls X ((allTests p X).mp hX)
  exact hv.2.1 d

def projected (c : C → ℝ) (i : Coord V C) := Sum.elim c (fun _ => 0) i

theorem projected_score (c : C → ℝ) (v : Coord V C → ℝ) :
    projected c ⬝ᵥ v = c ⬝ᵥ physical v := by
  simp [dotProduct,Fintype.sum_sum_type,projected,physical]

theorem extended_optimum (allTests : ∀ p X, X ∈ S p ↔ X.Valid (adj p))
    {c : C → ℤ} {r : C → ℕ} {m : ℕ} (opt : BoundedOptima (instanceSet S arcs target))
    (inj : Function.Injective r) (range : ∀ i, r i < m) (hc : 0 ≤ c)
    {z : Coord V C → ℝ}
    (best : TDI.minimizes (extended adj arcs target)
      (projected (decode (radix m r c))) z) :
    Digits (physical z) ∧ TDI.minimizes (instanceSet S arcs target) (decode c) (physical z) := by
  apply decode_optimum opt inj range hc
  refine ⟨(physical_iff allTests _).mpr ⟨z,best.1,rfl⟩,?_⟩
  intro y hy
  obtain ⟨v,hv,rfl⟩ := (physical_iff allTests y).mp hy
  simpa only [projected_score] using best.2 v hv

theorem extended_has_minimum (allTests : ∀ p X, X ∈ S p ↔ X.Valid (adj p))
    (opt : BoundedOptima (instanceSet S arcs target))
    {price : C → ℝ} (h : 0 ≤ price) :
    ∃ v, TDI.minimizes (extended adj arcs target) (projected price) v := by
  obtain ⟨x,hx,_⟩ := opt price h
  obtain ⟨v,hv,rfl⟩ := (physical_iff allTests _).mp hx.1
  refine ⟨v,hv,fun w hw => ?_⟩
  rw [projected_score,projected_score]
  exact hx.2 _ ((physical_iff allTests _).mpr ⟨w,hw,rfl⟩)

end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.extended_optimum
