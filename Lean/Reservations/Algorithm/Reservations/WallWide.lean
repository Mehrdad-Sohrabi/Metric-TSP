import Reservations.SpecialPoolCover
import Reservations.WallBudget
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! §§8–9. The advance part of a shared list of special-wall columns.
This is the interface of RuleThreeWall widened to cuts up to four,
so that it can also be used by rule (i). -/
noncomputable section
namespace Reservations.Purchase.Offer
open Finset TSPGap Cover Cover.CycleTree Hierarchy Multi Wall Matrix Twins
open scoped Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 9000


variable {n : ℕ} {I P C Aux : Type} [PartialOrder P] [Fintype P] [Fintype I] {V : P → Type}
  {H : Cells (Cities n) V} {F : Offer n I P C} {D : Diagram F H}

structure WideWall (D : Diagram F H) (S : ∀ q, Finset (Test (V q))) (sps : Aux → Special D)
    (x : Twins.Labels n) (c : Edge n → ℝ) where
  q : P
  w : V q
  hlast : Fin.last n ∉ H.node (H.child q w)
  hD : cutSum (splitPoint x F.root) (H.node (H.child q w)) ≤ 4
  hD2 : 2 ≤ cutSum (splitPoint x F.root) (H.node (H.child q w))
  k : ℕ
  dir : Fin k → Dir I
  owner : ∀ j, F.owner (dir j).1 = q
  head : ∀ j, H.child q w = D.design (dir j).1 (dir j).2
  A : Fin k → Finset (Cities n)
  hA : ∀ j, (↑(A j) : Set (Cities n)) = D.region (dir j).1 (!(dir j).2)
  Ane : ∀ j, (A j).Nonempty
  mass : Fin k → ℝ
  mnn : ∀ j, 0 ≤ mass j
  nowit : ∀ X : ↥(S q), X.val.outside = insert w X.val.inside →
    Admissible.Side (splitPoint x F.root) (H.node (H.child q w)) (Fin.last n)
      (H.expand X.val.inside) →
    Admissible.missing (splitPoint x F.root) (H.node (H.child q w)) (H.expand X.val.inside) ≤
        ∑ j ∈ univ.filter (fun j => A j ⊆ H.expand X.val.inside), mass j ∧
      ((cutSum (splitPoint x F.root) (H.node (H.child q w)) - 2) -
          (cutSum (splitPoint x F.root) (H.expand X.val.inside) - 2)) / 2 ≤
        ∑ j ∈ univ.filter (fun j => A j ⊆ (H.node (H.child q w) ∪ H.expand X.val.inside)ᶜ), mass j
  big : cutSum (splitPoint x F.root) (H.node (H.child q w)) - 2 ≤ ∑ j, mass j
  ax : Fin k → Fin k → Aux
  hax : ∀ j l, j ≠ l → (sps (ax j l)).q = q ∧ (sps (ax j l)).dir false = dir j ∧
    (sps (ax j l)).dir true = dir l
  base : ℝ
  ex : Fin k → ℝ
  hb : 0 ≤ base
  hex : ∀ j, 0 ≤ ex j
  hw : ∀ j l, j ≠ l →
    Diagram.costs (F.withAux fun a => (sps a).col c) c (.inr (ax j l)) ≤ base + ex j + ex l

namespace WideWall
variable {S : ∀ q, Finset (Test (V q))} {sps : Aux → Special D} {x : Twins.Labels n}
  {c : Edge n → ℝ}

theorem split_aux (vir : D.Virtual) {q : P} {w : V q} {i : I} {b : Bool}
    (owner : F.owner i = q) (head : H.child q w = D.design i b)
    {A : Finset (Cities n)} (ha : (↑A : Set (Cities n)) = D.region i (!b))
    {X : Test (V q)} (hv : X.Valid (D.adj q)) (wall : X.outside = insert w X.inside) :
    A ⊆ H.expand X.inside ∨ A ⊆ (H.node (H.child q w) ∪ H.expand X.inside)ᶜ := by
  subst q
  rcases opposite_side D vir hv wall (fun u hu => out_of_head head hu) with yes|no
  · exact .inl fun u hu => yes u (by rw [← ha]; exact hu)
  refine .inr fun u hu => mem_compl.mpr fun bad => no u (by rw [← ha]; exact hu) ?_
  rw [expand_insert_wall wall,union_comm]
  exact bad

/-- The tests of a rule (i) or (iii) wall with an admissible inner set. -/
def Xs (W : WideWall D S sps x c) : Finset ↥(S W.q) :=
  univ.filter fun X => X.val.outside = insert W.w X.val.inside ∧
    Admissible.Side (splitPoint x F.root) (H.node (H.child W.q W.w)) (Fin.last n)
      (H.expand X.val.inside)

/-- The budget of a rule (i) or (iii) wall: `base·(e/2) + ∑ ex·mass`. -/
def budget (W : WideWall D S sps x c) : ℝ :=
  W.base * ((cutSum (splitPoint x F.root) (H.node (H.child W.q W.w)) - 2) / 2) +
    ∑ j, W.ex j * W.mass j

/-- The rows covered at a rule (i) or (iii) wall. -/
def rows (W : WideWall D S sps x c) : Set (Rows S) :=
  {r | ∃ X ∈ W.Xs, r = ⟨W.q,X⟩}

/-- **The rule (i) or (iii) purchases at one wall.** -/
theorem advance [Fintype C] [Fintype Aux] (W : WideWall D S sps x c)
    (hx : x ∈ subtourLP n) {z : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1) (vir : D.Virtual)
    (valid : ∀ q X, X ∈ S q → X.Valid (D.adj q)) :
    ∃ v : C ⊕ Aux → ℝ, 0 ≤ v ∧
      (∀ r ∈ W.rows, 1 ≤ incoming x F.root (PrimaryFlow.factor z) (inner H r) (outer H r) +
        ∑ j, incidence S ((F.withAux fun a => (sps a).col c).arcs H)
          (F.withAux fun a => (sps a).col c).target (.inl r) j * v j) ∧
      ∑ j, Diagram.costs (F.withAux fun a => (sps a).col c) c j * v j ≤ W.budget := by
  let G := F.withAux fun a => (sps a).col c
  let M := incidence S (G.arcs H) G.target
  let B := H.node (H.child W.q W.w)
  let area := fun X : ↥(S W.q) => H.expand X.val.inside
  let Fam := W.Xs.image area
  have out (X) (hX : X ∈ W.Xs) : H.expand X.val.outside = area X ∪ B :=
    expand_insert_wall (mem_filter.mp hX).2.1
  let f : Finset (Cities n) → C ⊕ Aux → ℝ := fun A j =>
    if h : ∃ X ∈ W.Xs, area X = A then M (.inl ⟨W.q,h.choose⟩) j else 0
  have f_row (X) (hX : X ∈ W.Xs) (j) : f (area X) j = M (.inl ⟨W.q,X⟩) j := by
    have h : ∃ Y ∈ W.Xs, area Y = area X := ⟨X,hX,rfl⟩
    simp only [f,dif_pos h]
    refine incidence_congr G h.choose_spec.2 ?_ j
    rw [out _ h.choose_spec.1,out _ hX,h.choose_spec.2]
  have hf : ∀ A j, 0 ≤ f A j := by
    intro A j
    unfold f
    split
    · exact incidence_nonneg S G _ j
    exact le_rfl
  have sides : ∀ A ∈ Fam, Admissible.Side (splitPoint x F.root) B (Fin.last n) A := by
    intro A hA
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hA
    exact (mem_filter.mp hX).2.2
  have split : ∀ A ∈ Fam, ∀ j, W.A j ⊆ A ∨ W.A j ⊆ (B ∪ A)ᶜ := by
    intro A hA j
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hA
    exact split_aux vir (W.owner j) (W.head j) (W.hA j)
      (valid W.q X.val X.property) (mem_filter.mp hX).2.1
  have enters : ∀ A ∈ Fam, ∀ j k, W.A j ⊆ A → W.A k ⊆ (B ∪ A)ᶜ →
      f A (.inr (W.ax j k)) = 1 := by
    intro A hA j k hj hk
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hA
    have ne : j ≠ k := by
      rintro rfl
      obtain ⟨u,hu⟩ := W.Ane j
      exact mem_compl.mp (hk hu) (mem_union_right _ (hj hu))
    obtain ⟨hq,hj',hk'⟩ := W.hax j k ne
    rw [f_row X hX]
    refine Special.enters_family sps c (W.ax j k) X hq.symm ?_ ?_
    · rw [hj',← W.hA j]
      exact fun _ h => hj h
    rw [hk',← W.hA k,out X hX,union_comm]
    exact fun _ h => mem_compl.mp (hk h)
  obtain ⟨v,vnn,cover,costv⟩ := WallCharge.advance (Twins.split_feasible hx F.root) W.hlast
    W.hD W.hD2 Fam sides W.mass W.mnn W.A W.Ane split
    (fun A ha => by
      obtain ⟨X,hX,rfl⟩ := mem_image.mp ha
      exact W.nowit X (mem_filter.mp hX).2.1 (mem_filter.mp hX).2.2)
    W.big (fun j k => .inr (W.ax j k)) (Diagram.costs G c) W.base W.ex W.hb W.hex W.hw f hf enters
  refine ⟨v,vnn,?_,costv⟩
  rintro _ ⟨X,hX,rfl⟩
  have side := sides (area X) (mem_image_of_mem area hX)
  have cov := cover (area X) (mem_image_of_mem area hX)
  change 1 ≤ incoming x F.root (PrimaryFlow.factor z) (area X) (H.expand X.val.outside) +
    ∑ j, M (.inl ⟨W.q,X⟩) j * v j
  rw [out X hX]
  apply TwoChain.not_deficient hx F.root (PrimaryFlow.scale hz) side.root subset_union_left
  rw [union_sdiff_cancel_left side.off]
  simpa only [f_row X hX] using cov

/-- **A deficient row of a rule (i) or (iii) wall is covered.** -/
theorem mem_rows (W : WideWall D S sps x c) (hx : x ∈ subtourLP n) {z : ℝ}
    (hz : z ∈ Set.Ioo (0:ℝ) 1) (valid : ∀ q X, X ∈ S q → X.Valid (D.adj q)) (r : Rows S)
    (hq : r.fst = W.q) (hwall : outer H r \ inner H r = H.node (H.child W.q W.w))
    (one : r.snd.val.wallSize = 1)
    (short : incoming x F.root (PrimaryFlow.factor z) (inner H r) (outer H r) < 1) :
    r ∈ W.rows := by
  obtain ⟨q',X⟩ := r
  change q' = W.q at hq
  subst hq
  have hwX := row_wall valid X one hwall
  exact ⟨X,mem_filter.mpr ⟨mem_univ _,hwX,deficient_side hx hz valid X hwX one short⟩,rfl⟩

end WideWall

/-- **The rule (i) or (iii) purchases at all rule (i) or (iii) walls.** One advance vector covers every
admissible test of every rule (i) or (iii) wall, at cost at most the sum of the walls' budgets. -/
theorem rules_wide_advance [Fintype C] [Fintype Aux] {S : ∀ q, Finset (Test (V q))}
    {sps : Aux → Special D} {x : Twins.Labels n} {c : Edge n → ℝ} {m : ℕ}
    (walls : Fin m → WideWall D S sps x c) (hx : x ∈ subtourLP n) {z : ℝ}
    (hz : z ∈ Set.Ioo (0:ℝ) 1) (vir : D.Virtual) (valid : ∀ q X, X ∈ S q → X.Valid (D.adj q)) :
    ∃ v : C ⊕ Aux → ℝ, 0 ≤ v ∧
      (∀ t, ∀ r ∈ (walls t).rows, 1 ≤ incoming x F.root (PrimaryFlow.factor z) (inner H r) (outer H r) +
        ∑ j, incidence S ((F.withAux fun a => (sps a).col c).arcs H)
          (F.withAux fun a => (sps a).col c).target (.inl r) j * v j) ∧
      ∑ j, Diagram.costs (F.withAux fun a => (sps a).col c) c j * v j ≤ ∑ t, (walls t).budget :=
  advance_union (fun r j => incidence S ((F.withAux fun a => (sps a).col c).arcs H)
      (F.withAux fun a => (sps a).col c).target (.inl r) j)
    (fun r j => incidence_nonneg S _ (.inl r) j) _ _ (fun t => (walls t).rows)
    (fun t => (walls t).budget) fun t => (walls t).advance hx hz vir valid

end Reservations.Purchase.Offer

#print axioms Reservations.Purchase.Offer.rules_wide_advance
