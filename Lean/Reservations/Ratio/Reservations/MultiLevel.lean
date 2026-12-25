import Reservations.Optimal

/-!
# Simultaneous uncrossing of a multilevel covering problem

A local test block may have its own finite child type. Each global column
is represented at each level by a local directed arc or an exclusion.
Primary direction requirements are separate rows and are never changed.
The lifting rules specify how the local tests sit in the common hierarchy.
-/
noncomputable section
namespace Reservations.Multi
open Finset Matrix Cover Wall
open scoped Classical
set_option maxHeartbeats 1500000

variable {P D C U R : Type} {V : P → Type}
variable [Fintype P] [∀ p, Fintype (V p)] [∀ p, DecidableEq (V p)]
variable [Fintype D] [DecidableEq D] [Fintype C]

abbrev Rows (S : ∀ p, Finset (Test (V p))) := Σ p, ↥(S p)
abbrev LocalArcs (V : P → Type) (C : Type) := ∀ p, C → Option (V p × Option (V p))

def incidence (S : ∀ p, Finset (Test (V p))) (arcs : LocalArcs V C)
    (target : C → Option D) : Matrix (Rows S ⊕ D) C ℝ :=
  Matrix.of fun row c => match row with
    | .inl ⟨p,t⟩ => Test.coeff (arcs p c) t.val
    | .inr d => if target c = some d then 1 else 0

def demand (S : ∀ p, Finset (Test (V p))) : Rows S ⊕ D → ℝ :=
  Sum.elim (fun i => i.snd.val.demand) (fun _ => 1)

def Laminar {S : ∀ p, Finset (Test (V p))} (z : Rows S ⊕ D → ℝ) : Prop :=
  ∀ p (i j : ↥(S p)), 0 < z (.inl ⟨p,i⟩) → 0 < z (.inl ⟨p,j⟩) →
    (i.val.inside ∩ j.val.inside).Nonempty → i.val.Below j.val ∨ j.val.Below i.val

theorem local_selection {W : Type} [Fintype W] [DecidableEq W]
    {adj : W → W → Prop} (conn : ∀ d e, Relation.ReflTransGen adj d e)
    (S : Finset (Test W)) (allTests : ∀ X, X ∈ S ↔ X.Valid adj)
    (z : ↥S → ℝ) (hz : ∀ i, 0 ≤ z i) :
    ∃ w : ↥S → ℝ, (∀ i, 0 ≤ w i) ∧
      (∀ a, (∑ i, w i * Test.coeff a i.val) ≤ ∑ i, z i * Test.coeff a i.val) ∧
      (∑ i, w i * i.val.demand) = (∑ i, z i * i.val.demand) ∧
      ∀ i j, 0 < w i → 0 < w j → (i.val.inside ∩ j.val.inside).Nonempty →
        i.val.Below j.val ∨ j.val.Below i.val := by
  let Z := fun X => if h : X ∈ S then z ⟨X,h⟩ else 0
  have hZ : Test.Supported adj Z := by
    refine fun X => ⟨?_,fun bad => dite_eq_right (fun h => bad ((allTests X).mp h))⟩
    unfold Z
    split
    · exact hz _
    · exact le_rfl
  obtain ⟨y,hy,loads,price,lam⟩ := Test.uncross conn Z hZ
  have old (f : Test W → ℝ) :
      Test.pair Z f = ∑ i : ↥S, z i * f i.val := by
    rw [TDI.pair_over allTests hZ]
    refine sum_congr rfl fun i _ => ?_
    simp [Z,i.property]
  refine ⟨fun i => y i.val,fun i => (hy _).1,?_,?_,fun i j => lam _ _⟩
  · intro a
    simpa only [TDI.pair_over allTests hy,old] using loads a
  · simpa only [TDI.pair_over allTests hy,old] using price

variable {adj : ∀ p, V p → V p → Prop}
    {S : ∀ p, Finset (Test (V p))}

omit [Fintype C] in
theorem simultaneous (conn : ∀ p d e, Relation.ReflTransGen (adj p) d e)
    (allTests : ∀ p X, X ∈ S p ↔ X.Valid (adj p))
    (arcs : LocalArcs V C) (target : C → Option D)
    (z : Rows S ⊕ D → ℝ) (hz : ∀ i, 0 ≤ z i) :
    ∃ y : Rows S ⊕ D → ℝ, (∀ i, 0 ≤ y i) ∧ Laminar y ∧
      (∀ j, (y ᵥ* incidence S arcs target) j ≤ (z ᵥ* incidence S arcs target) j) ∧
      y ⬝ᵥ demand S = z ⬝ᵥ demand S := by
  choose w hpos hle heq hlam using fun p => local_selection (conn p) (S p) (allTests p)
    (fun i => z (.inl ⟨p,i⟩)) (fun i => hz _)
  let y : Rows S ⊕ D → ℝ := Sum.elim (fun i => w i.1 i.2) (fun d => z (.inr d))
  refine ⟨y,?_,fun p => hlam p,?_,?_⟩
  · rintro (⟨p,i⟩|d)
    · exact hpos p i
    · exact hz _
  · intro j
    simp only [vecMul,dotProduct,Fintype.sum_sum_type,Fintype.sum_sigma,y,
      Sum.elim_inl,Sum.elim_inr]
    exact add_le_add (sum_le_sum fun p _ => hle p (arcs p j)) le_rfl
  · simp only [dotProduct,Fintype.sum_sum_type,Fintype.sum_sigma,y,demand,
      Sum.elim_inl,Sum.elim_inr]
    exact congrArg (· + _) (sum_congr rfl fun p _ => heq p)

variable [PartialOrder P] [DecidableEq P] [PartialOrder R] [Fintype R] [DecidableEq R]
    [DecidableEq U]

/-- Geometric interpretation of all tests and columns before uncrossing.
R includes dummy pairs for primary directions. Only between-level nesting is
assumed. Within-level nesting on the new support follows from uncrossing. -/
structure Lift (S : ∀ p, Finset (Test (V p))) (arcs : LocalArcs V C)
    (target : C → Option D) (U R : Type) [DecidableEq U] [PartialOrder R] where
  test : R → Test U
  loc : Rows S → R
  attach : D → R
  owner : R → P
  parent : D → P
  globalArc : C → Option (U × Option U)
  scope : C → Scope D P
  order : ∀ i j, i ≤ j ↔ (test i).Below (test j)
  nonempty : ∀ i, (test i).inside.Nonempty
  mono : Monotone owner
  lower : ∀ d, owner (attach d) < parent d
  directions : ∀ c, (scope c).direction = target c
  entry : ∀ p (i : ↥(S p)) c,
    Test.coeff (arcs p c) i.val =
    if (scope c).counts parent (owner (loc ⟨p,i⟩))
    then Test.coeff (globalArc c) (test (loc ⟨p,i⟩)) else 0
  primary : ∀ c d, scope c = .primary d →
    Test.coeff (globalArc c) (test (attach d)) = 1
  ancestor : ∀ c d, scope c = .primary d → ∀ i, attach d < i →
    owner i ≠ parent d → Test.coeff (globalArc c) (test i) = 0
  dummy : ∀ d i, ((test (attach d)).inside ∩ (test i).inside).Nonempty →
    attach d ≤ i ∨ i ≤ attach d
  different : ∀ i j : Rows S, i.fst ≠ j.fst →
    ((test (loc i)).inside ∩ (test (loc j)).inside).Nonempty →
    loc i ≤ loc j ∨ loc j ≤ loc i
  same : ∀ p (i j : ↥(S p)),
    ((test (loc ⟨p,i⟩)).inside ∩ (test (loc ⟨p,j⟩)).inside).Nonempty →
    (i.val.inside ∩ j.val.inside).Nonempty
  preserve : ∀ p (i j : ↥(S p)), i.val.Below j.val → loc ⟨p,i⟩ ≤ loc ⟨p,j⟩

variable {arcs : LocalArcs V C} {target : C → Option D}

def selected (y : Rows S ⊕ D → ℝ) : Finset (Rows S ⊕ D) :=
  univ.filter fun r => 0 < y r

namespace Lift
variable (L : Lift S arcs target U R)
abbrev used (L : Lift S arcs target U R) (y : Rows S ⊕ D → ℝ) :=
  {i : R // (∃ d, L.attach d = i) ∨ (∃ j, 0 < y (.inl j) ∧ L.loc j = i)}

omit [Fintype P] [∀ p, Fintype (V p)] [Fintype D] [Fintype C] [DecidableEq D] [DecidableEq R] [Fintype R] in
theorem comparable {y : Rows S ⊕ D → ℝ} (hl : Laminar y)
    (i j : L.used y) (meet : ((L.test i.val).inside ∩ (L.test j.val).inside).Nonempty) :
    i.val ≤ j.val ∨ j.val ≤ i.val := by
  obtain ⟨i,hi⟩ := i
  obtain ⟨j,hj⟩ := j
  change ((L.test i).inside ∩ (L.test j).inside).Nonempty at meet
  change i ≤ j ∨ j ≤ i
  rcases hi with ⟨d,rfl⟩ | ⟨⟨p,t⟩,ht,rfl⟩
  · exact L.dummy d _ meet
  rcases hj with ⟨d,rfl⟩ | ⟨⟨q,u⟩,hu,rfl⟩
  · rw [inter_comm] at meet
    exact (L.dummy d _ meet).symm
  by_cases h : p = q
  · subst q
    exact (hl p t u ht hu (L.same p t u meet)).imp (L.preserve p t u) (L.preserve p u t)
  · exact L.different ⟨p,t⟩ ⟨q,u⟩ h meet

omit [Fintype C] [∀ p, Fintype (V p)] in
include L in
theorem restricted_tu {y : Rows S ⊕ D → ℝ} (hl : Laminar y) :
    ((incidence S arcs target).submatrix (fun i : ↥(selected y) => i.val) id).IsTotallyUnimodular := by
  classical
  let K := L.used y
  let _ : Fintype K := Fintype.ofFinite K
  let test : K → Test U := fun i => L.test i.val
  let owner : K → P := fun i => L.owner i.val
  let atD : D → K := fun d => ⟨L.attach d, .inl ⟨d,rfl⟩⟩
  have tu := Wall.actual_tu test (fun i j => L.order i.val j.val) (fun i => L.nonempty i.val)
    (fun i j h => L.comparable hl i j h) owner (fun _ _ h => L.mono h)
    atD L.parent (fun d => L.lower d) L.globalArc L.scope L.primary
    (fun c d hc i h h' => L.ancestor c d hc i.val h h')
  let keep : ↥(selected y) → K ⊕ D := fun i =>
    match i with
    | ⟨.inl j,hj⟩ => .inl ⟨L.loc j,.inr ⟨j,(mem_filter.mp hj).2,rfl⟩⟩
    | ⟨.inr d,_⟩ => .inr d
  convert tu.submatrix keep id using 1
  ext i c
  rcases i with ⟨⟨p,t⟩|d,hi⟩
  · exact L.entry p t c
  · simp [incidence,keep,actualMatrix,L.directions]

end Lift

omit [Fintype C] in
theorem repack (L : Lift S arcs target U R)
    (conn : ∀ p d e, Relation.ReflTransGen (adj p) d e)
    (allTests : ∀ p X, X ∈ S p ↔ X.Valid (adj p)) :
    TDI.Repack (incidence S arcs target) (demand S) := by
  intro z hz
  obtain ⟨y,hn,hl,ha,hb⟩ := simultaneous conn allTests arcs target z hz
  have restriction (f : Rows S ⊕ D → ℝ) :
      (∑ i : ↥(selected y), y i.val * f i.val) = ∑ i, y i * f i := by
    rw [sum_coe_sort (selected y) (fun i => y i * f i)]
    refine sum_subset (subset_univ _) fun i _ hi => ?_
    have he := le_antisymm
      (le_of_not_gt fun h => hi (mem_filter.mpr ⟨mem_univ _, h⟩)) (hn i)
    rw [he,zero_mul]
  refine ⟨selected y,L.restricted_tu hl,fun i => y i.val,⟨fun _ => hn _,?_⟩,?_⟩
  · intro j
    exact (restriction (fun i => incidence S arcs target i j)).trans_le (ha j)
  · exact hb.symm.trans_le (restriction (demand S)).symm.le

omit [PartialOrder P] [DecidableEq P] [Fintype P] [∀ p, Fintype (V p)] [Fintype C] [Fintype D] in
theorem binary (i : Rows S ⊕ D) (c : C) :
    incidence S arcs target i c = 0 ∨ incidence S arcs target i c = 1 := by
  rcases i with ⟨p,t⟩|d
  · change Test.coeff (arcs p c) t.val = 0 ∨ Test.coeff (arcs p c) t.val = 1
    rcases arcs p c with _|⟨v,_|w⟩ <;> simp only [Test.coeff] <;> (try split_ifs) <;> simp
  · simp only [incidence,of_apply]
    split_ifs <;> simp

omit [∀ p, DecidableEq (V p)] [PartialOrder P] [DecidableEq P] [Fintype P] [∀ p, Fintype (V p)] [Fintype D] [DecidableEq D] in
theorem demands (allTests : ∀ p X, X ∈ S p ↔ X.Valid (adj p)) (i : Rows S ⊕ D) :
    demand S i = 1 ∨ demand S i = 2 := by
  rcases i with ⟨p,t⟩|d
  · have h := ((allTests p _).mp t.property).2
    change t.val.demand = 1 ∨ t.val.demand = 2
    have h' : t.val.wallSize = 0 ∨ t.val.wallSize = 1 := by omega
    rcases h' with h'|h' <;> norm_num [Test.demand,h']
  · exact .inl rfl

/-- The actual covering matrix has an integral optimum at nonnegative real
prices, provided each row has an available column and the local tests lift
as specified. Dummy and auxiliary rows are absent from the primal solution.
This conclusion does not assume the full matrix is totally unimodular. -/
theorem optimal_cover (L : Lift S arcs target U R)
    (conn : ∀ p d e, Relation.ReflTransGen (adj p) d e)
    (allTests : ∀ p X, X ∈ S p ↔ X.Valid (adj p))
    {cost : C → ℝ} (hc : 0 ≤ cost)
    (available : ∀ i, ∃ j, incidence S arcs target i j = 1) :
    let A := incidence S arcs target
    let b : Rows S ⊕ D → ℝ := demand S
    ∃ x ∈ (TDI.cover A b).extremePoints ℝ, TDI.minimizes (TDI.cover A b) cost x ∧
      TDI.integral x ∧ (∀ j, x j = 0 ∨ x j = 1 ∨ x j = 2) ∧
      ∃ z ∈ TDI.packing A cost, z ⬝ᵥ b = cost ⬝ᵥ x := by
  have hdem : ∀ i : Rows S ⊕ D, demand S i = 1 ∨ demand S i = 2 := demands allTests
  have cap : ∀ i : Rows S ⊕ D, demand S i ≤ 2 := by
    intro i
    rcases hdem i with h|h <;> norm_num [h]
  have feas := Optimal.feasible_of_witnesses binary cap available
  obtain ⟨x,hx,hm,hi,ht,_,hd⟩ := Optimal.optimal_integral_cover binary hdem
    (repack L conn allTests) hc feas univ.toList (fun j => mem_toList.mpr (mem_univ j))
  exact ⟨x,hx,hm,hi,ht,hd⟩

/-- The fractional comparison can depend on the laminar support. In particular
it need not be a feasible solution of the full primal problem. -/
theorem priced (L : Lift S arcs target U R)
    (conn : ∀ p d e, Relation.ReflTransGen (adj p) d e)
    (allTests : ∀ p X, X ∈ S p ↔ X.Valid (adj p))
    {cost : C → ℝ} (hc : 0 ≤ cost)
    (available : ∀ i, ∃ j, incidence S arcs target i j = 1)
    {cap : ℝ}
    (offer : ∀ y ∈ TDI.packing (incidence S arcs target) cost, Laminar y →
      ∃ u : C → ℝ, 0 ≤ u ∧
        (∀ i, 0 < y i → demand S i ≤ (incidence S arcs target *ᵥ u) i) ∧
        cost ⬝ᵥ u ≤ cap) :
    ∃ x ∈ TDI.cover (incidence S arcs target) (demand S),
      (∀ j, x j = 0 ∨ x j = 1 ∨ x j = 2) ∧ cost ⬝ᵥ x ≤ cap := by
  obtain ⟨x,_,hm,_,ht,z,hz,hval⟩ := optimal_cover L conn allTests hc available
  obtain ⟨y,hn,hl,loads,price⟩ := simultaneous conn allTests arcs target z hz.1
  have hy : y ∈ TDI.packing (incidence S arcs target) cost :=
    ⟨hn, fun j => (loads j).trans (hz.2 j)⟩
  obtain ⟨u,hu,hpaid,hcap⟩ := offer y hy hl
  refine ⟨x,hm.1,ht,?_⟩
  calc
    cost ⬝ᵥ x = y ⬝ᵥ demand S := (price.trans hval).symm
    _ ≤ cost ⬝ᵥ u := Optimal.positive_rows_suffice hy hu hpaid
    _ ≤ cap := hcap

end Reservations.Multi
