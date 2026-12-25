import Reservations.SpecialCombine

/-!
# Rule (i): flexible directions on both sides of every admissible test

Rule (i) retains a wall `D` when the flexible mass on one split exceeds `1 + e(D)`. Then every
admissible inner set `W` (with `Y = V' ∖ (D ∪ W)`) has flexible directions on both sides: the
mass into `Y` is at most `x'(D,Y) = cut(D) − x'(D,W) < cut(D) − 1`, since `W` sends more than one
unit to `D`, and symmetrically the mass into `W` is below `cut(D) − 1`, since `Y` sends more than
one unit to `D` (`Admissible.Side.into`, `Side.away`).

* `rule_i_sides`: the numerical statement, for any flows carried from the wall into opposite
  cells that each lie inside `W` or inside `Y`, with combined mass on every pair at most `x'`.
* `rule_i_cand`: with an auxiliary column for every ordered pair of distinct directions, every
  admissible test of the wall's node with this wall has an entering column. This is the input
  `cand` of `paperSpecialFlows_walls` at a rule (i) wall.
-/
noncomputable section
namespace Reservations.Purchase.Offer
open Finset TSPGap Cover Cover.CycleTree Hierarchy Multi Wall Matrix Twins
open scoped Classical

/-- **Rule (i).** Flows from the wall `Dw` into opposite cells, each inside the admissible inner
set `W` or outside `Dw ∪ W`, with combined mass at most `x'` on every pair. If their total
exceeds `cut(Dw) − 1`, positive mass goes into `W` and positive mass goes outside `Dw ∪ W`. -/
theorem rule_i_sides {n : ℕ} {x' : Sym2 (Fin (n+1)) → ℝ} (hx' : x' ∈ subtourLP (n+1))
    {Dw W : Finset (Fin (n+1))} (hlast : Fin.last n ∉ Dw)
    (side : Admissible.Side x' Dw (Fin.last n) W)
    {ι : Type} [Fintype ι] (A : ι → Finset (Fin (n+1))) (a : ι → Fin (n+1) → Fin (n+1) → ℝ)
    (ann : ∀ j h t, 0 ≤ a j h t) (supp : ∀ j h t, a j h t ≠ 0 → h ∈ Dw ∧ t ∈ A j)
    (cap : ∀ h ∈ Dw, ∀ t, ∑ j, a j h t ≤ x' s(h,t))
    (sides : ∀ j, A j ⊆ W ∨ A j ⊆ (Dw ∪ W)ᶜ)
    (big : cutSum x' Dw - 1 < ∑ j, ∑ h, ∑ t, a j h t) :
    (∃ j, A j ⊆ W ∧ 0 < ∑ h, ∑ t, a j h t) ∧
      (∃ k, A k ⊆ (Dw ∪ W)ᶜ ∧ 0 < ∑ h, ∑ t, a k h t) := by
  set Y := (Dw ∪ W)ᶜ with hY
  have vol_nn : ∀ j, 0 ≤ ∑ h, ∑ t, a j h t := fun j =>
    sum_nonneg fun h _ => sum_nonneg fun t _ => ann j h t
  -- the mass of the directions with opposite cells inside `B` is at most `x'(Dw, B)`
  have into : ∀ B : Finset (Fin (n+1)),
      ∑ j ∈ univ.filter (fun j => A j ⊆ B), ∑ h, ∑ t, a j h t ≤ pairSum x' Dw B := by
    intro B
    have step : ∀ j ∈ univ.filter (fun j => A j ⊆ B),
        ∑ h, ∑ t, a j h t = ∑ h ∈ Dw, ∑ t ∈ B, a j h t := by
      intro j hj
      have hjB := (mem_filter.mp hj).2
      rw [← sum_subset (subset_univ Dw) (fun h _ hh => sum_eq_zero fun t _ => by
        by_contra ne
        exact hh (supp j h t ne).1)]
      refine sum_congr rfl fun h _ => ?_
      exact (sum_subset (subset_univ B) (fun t _ ht => by
        by_contra ne
        exact ht (hjB (supp j h t ne).2))).symm
    rw [sum_congr rfl step]
    calc ∑ j ∈ univ.filter (fun j => A j ⊆ B), ∑ h ∈ Dw, ∑ t ∈ B, a j h t
        ≤ ∑ j, ∑ h ∈ Dw, ∑ t ∈ B, a j h t :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j _ _ =>
            sum_nonneg fun h _ => sum_nonneg fun t _ => ann j h t
      _ = ∑ h ∈ Dw, ∑ t ∈ B, ∑ j, a j h t := by
          rw [sum_comm]
          refine sum_congr rfl fun h _ => ?_
          rw [sum_comm]
      _ ≤ ∑ h ∈ Dw, ∑ t ∈ B, x' s(h,t) :=
          sum_le_sum fun h hh => sum_le_sum fun t _ => cap h hh t
      _ = pairSum x' Dw B := rfl
  -- the total splits by sides
  have total : ∑ j, ∑ h, ∑ t, a j h t ≤
      ∑ j ∈ univ.filter (fun j => A j ⊆ W), ∑ h, ∑ t, a j h t +
        ∑ j ∈ univ.filter (fun j => A j ⊆ Y), ∑ h, ∑ t, a j h t := by
    rw [← sum_filter_add_sum_filter_not univ (fun j => A j ⊆ W)]
    refine add_le_add le_rfl (sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ => vol_nn j)
    intro j hj
    rw [mem_filter] at hj ⊢
    exact ⟨mem_univ _,(sides j).resolve_left hj.2⟩
  -- the cut of the wall splits into its pairs with `W` and with `Y`
  have hWY : Disjoint W Y := by
    rw [hY]
    exact disjoint_left.mpr fun v hv hv' => (mem_compl.mp hv') (mem_union_right _ hv)
  have hcompl : Dwᶜ = W ∪ Y := by
    ext v
    simp only [hY,mem_compl,mem_union]
    constructor
    · intro hv
      by_cases hw : v ∈ W
      · exact .inl hw
      · exact .inr fun h => h.elim hv hw
    · rintro (hw|hy) hd
      · exact disjoint_left.mp side.off hw hd
      · exact hy (.inl hd)
  have hcut := Admissible.cut_two (x := x') hWY hcompl
  have hin := Admissible.Side.into hx' side
  have hout := Admissible.Side.away hx' hlast side
  rw [pairSum_comm x' W Dw] at hin
  rw [pairSum_comm x' _ Dw] at hout
  have sumW := into W
  have sumY := into Y
  constructor
  · by_contra hno
    push Not at hno
    have zero : ∑ j ∈ univ.filter (fun j => A j ⊆ W), ∑ h, ∑ t, a j h t = 0 :=
      sum_eq_zero fun j hj => le_antisymm (hno j (mem_filter.mp hj).2) (vol_nn j)
    linarith
  · by_contra hno
    push Not at hno
    have zero : ∑ j ∈ univ.filter (fun j => A j ⊆ Y), ∑ h, ∑ t, a j h t = 0 :=
      sum_eq_zero fun j hj => le_antisymm (hno j (mem_filter.mp hj).2) (vol_nn j)
    linarith

variable {n : ℕ} {I P C Aux : Type} [PartialOrder P] [Fintype P] {V : P → Type}
  {H : Cells (Cities n) V} {F : Offer n I P C} {D : Diagram F H}

/-- At a valid test of a node with wall child `w`, the opposite cell of a direction owned by the
node with designated head `w` lies inside the inner set or outside the outer set. -/
theorem opposite_split (vir : D.Virtual) {S : ∀ q, Finset (Test (V q))}
    (valid : ∀ q X, X ∈ S q → X.Valid (D.adj q)) {q : P} {w : V q} (X : ↥(S q))
    (hwX : X.val.outside = insert w X.val.inside) {i : I} {b : Bool} (owner : F.owner i = q)
    (head : H.child q w = D.design i b) {A' : Finset (Cities n)}
    (hA : (↑A' : Set (Cities n)) = D.region i (!b)) :
    A' ⊆ H.expand X.val.inside ∨ A' ⊆ (H.node (H.child q w) ∪ H.expand X.val.inside)ᶜ := by
  have hout := expand_insert_wall (H := H) hwX
  have hcase : (∀ u ∈ D.region i (!b), u ∈ H.expand X.val.inside) ∨
      (∀ u ∈ D.region i (!b), u ∉ H.expand X.val.outside) := by
    have hv := valid q X.val X.property
    clear hout
    revert head hv hwX
    generalize X.val = Y
    subst owner
    intro hwY hh hv
    exact opposite_side D vir hv hwY (fun u hu => out_of_head hh hu)
  rcases hcase with h|h
  · left
    intro u hu
    exact h u (by rw [← hA]; exact hu)
  · right
    intro u hu
    rw [mem_compl]
    intro hmem
    apply h u (by rw [← hA]; exact hu)
    rw [hout,union_comm]
    exact hmem

/-- **Entering columns at a rule (i) wall.** The flexible directions `dir j` at the wall `w` of
`q` carry pool mass above `cut(w) − 1`. With an auxiliary column `ax j k` for every ordered pair of
distinct directions, every admissible test of `q` with wall `w` has an entering auxiliary
column, of price at most the common bound of these columns. -/
theorem rule_i_cand [Fintype I] [Fintype Aux] {x : Twins.Labels n} (hx : x ∈ subtourLP n)
    (vir : D.Virtual) {S : ∀ q, Finset (Test (V q))} (valid : ∀ q X, X ∈ S q → X.Valid (D.adj q))
    {c : Edge n → ℝ} {s : I → ℝ} (pool : PrimaryFlow F x c s) (sps : Aux → Special D)
    (q : P) (w : V q) (hlast : Fin.last n ∉ H.node (H.child q w))
    {ι : Type} [Fintype ι] (dir : ι → Dir I) (dinj : Function.Injective dir)
    (owner : ∀ j, F.owner (dir j).1 = q) (head : ∀ j, H.child q w = D.design (dir j).1 (dir j).2)
    (A : ι → Finset (Cities n))
    (hA : ∀ j, (↑(A j) : Set (Cities n)) = D.region (dir j).1 (!(dir j).2))
    (big : cutSum (splitPoint x F.root) (H.node (H.child q w)) - 1 <
      ∑ j, ∑ h, ∑ t, pool.a (dir j) h t)
    (ax : ι → ι → Aux)
    (hax : ∀ j k, j ≠ k → (sps (ax j k)).q = q ∧ (sps (ax j k)).dir false = dir j ∧
      (sps (ax j k)).dir true = dir k)
    {price : ℝ} (hprice : ∀ j k, j ≠ k →
      Diagram.costs (F.withAux fun a => (sps a).col c) c (.inr (ax j k)) ≤ price)
    (X : ↥(S q)) (hwX : X.val.outside = insert w X.val.inside)
    (side : Admissible.Side (splitPoint x F.root) (H.node (H.child q w)) (Fin.last n)
      (H.expand X.val.inside)) :
    ∃ j, incidence S ((F.withAux fun a => (sps a).col c).arcs H)
        (F.withAux fun a => (sps a).col c).target (.inl ⟨q,X⟩) j = 1 ∧
      Diagram.costs (F.withAux fun a => (sps a).col c) c j ≤ price := by
  have supp : ∀ j h t, pool.a (dir j) h t ≠ 0 → h ∈ H.node (H.child q w) ∧ t ∈ A j := by
    intro j h t ne
    obtain ⟨h1,h2⟩ := pool.support D ne
    refine ⟨by rw [head j]; exact h1,?_⟩
    have : t ∈ (↑(A j) : Set (Cities n)) := by rw [hA j]; exact h2
    exact this
  have cap : ∀ h ∈ H.node (H.child q w), ∀ t,
      ∑ j, pool.a (dir j) h t ≤ splitPoint x F.root s(h,t) := by
    intro h hh t
    have hne : h ≠ Fin.last n := fun e => hlast (e ▸ hh)
    calc ∑ j, pool.a (dir j) h t = ∑ d ∈ univ.image dir, pool.a d h t :=
          (sum_image (f := fun d => pool.a d h t) fun j _ k _ e => dinj e).symm
      _ ≤ ∑ d, pool.a d h t :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun d _ _ => pool.nn d h t
      _ ≤ cleared x F.root h t := pool.split h t
      _ ≤ directed x F.root 1 h t := cleared_le hx F.root le_rfl h t
      _ = splitPoint x F.root s(h,t) := by
          unfold directed
          rw [ite_eq_right hne,one_mul]
  obtain ⟨⟨j,hjW,hjpos⟩,⟨k,hkY,hkpos⟩⟩ := rule_i_sides (split_feasible hx F.root) hlast side A
    (fun j => pool.a (dir j)) (fun j h t => pool.nn _ h t) supp cap
    (fun j => opposite_split vir valid X hwX (owner j) (head j) (hA j)) big
  have hjk : j ≠ k := by
    rintro rfl
    obtain ⟨h,-,hh⟩ := exists_ne_zero_of_sum_ne_zero hjpos.ne'
    obtain ⟨t,-,ht⟩ := exists_ne_zero_of_sum_ne_zero hh
    have hmem := (supp j h t ht).2
    exact (mem_compl.mp (hkY hmem)) (mem_union_right _ (hjW hmem))
  obtain ⟨e1,e2,e3⟩ := hax j k hjk
  refine ⟨.inr (ax j k),Special.enters_family sps c (ax j k) X e1.symm ?_ ?_,hprice j k hjk⟩
  · rw [e2]
    intro u hu
    rw [← hA j] at hu
    exact hjW hu
  · rw [e3]
    intro u hu hmem
    rw [← hA k] at hu
    rw [expand_insert_wall hwX] at hmem
    exact (mem_compl.mp (hkY hu)) (by rw [union_comm]; exact hmem)

/-- **A deficient wall row has an admissible inner set.** At a valid test with one wall child `w`,
if the scaled incoming mass is below one, the inner set is a side of the wall in the sense of
`Admissible.Side`: nonempty, disjoint from the wall, avoiding the twin, and sending less than one
unit outside the wall. -/
theorem deficient_side {x : Twins.Labels n} (hx : x ∈ subtourLP n) {z : ℝ}
    (hz : z ∈ Set.Ioo (0:ℝ) 1)
    {S : ∀ q, Finset (Test (V q))} (valid : ∀ q X, X ∈ S q → X.Valid (D.adj q))
    {q : P} {w : V q} (X : ↥(S q)) (hwX : X.val.outside = insert w X.val.inside)
    (one : X.val.wallSize = 1)
    (short : incoming x F.root (PrimaryFlow.factor z) (H.expand X.val.inside)
      (H.expand X.val.outside) < 1) :
    Admissible.Side (splitPoint x F.root) (H.node (H.child q w)) (Fin.last n)
      (H.expand X.val.inside) := by
  have hv := valid q X.val X.property
  have hwi : w ∉ X.val.inside := by
    intro hw
    rw [insert_eq_of_mem hw] at hwX
    unfold Test.wallSize at one
    rw [hwX,Nat.sub_self] at one
    exact absurd one (by norm_num)
  have nolast : ∀ u ∈ H.expand X.val.inside, u ≠ Fin.last n := by
    intro u hu e
    have hq : u ∈ H.node D.top := (H.order _ _).mpr (D.below _) (H.expand_sub hu)
    exact ((D.exterior u).mpr e) hq
  have hlast : Fin.last n ∉ H.expand X.val.inside := fun h => nolast _ h rfl
  refine ⟨?_,?_,hlast,?_⟩
  · obtain ⟨e,he⟩ := hv.1.nonempty
    obtain ⟨u,hu⟩ := H.point (H.child q e)
    exact ⟨u,H.expand_iff.mpr ⟨e,he,(H.found q u e).mpr hu⟩⟩
  · rw [Finset.disjoint_left]
    intro u hu hw
    obtain ⟨e,he,hue⟩ := H.expand_iff.mp hu
    have l2 := (H.found q u w).mpr hw
    rw [hue] at l2
    cases l2
    exact hwi he
  · have heq := incoming_eq x F.root (PrimaryFlow.factor z) hlast (H.expand X.val.outside)
    rw [expand_insert_wall hwX,union_comm] at heq
    rw [expand_insert_wall hwX,union_comm,heq] at short
    have hf := PrimaryFlow.scale hz
    have hp : 0 ≤ pairSum (splitPoint x F.root) (H.expand X.val.inside)
        (H.node (H.child q w) ∪ H.expand X.val.inside)ᶜ :=
      pairSum_nonneg (split_feasible hx F.root).1 _ _
    nlinarith

end Reservations.Purchase.Offer
