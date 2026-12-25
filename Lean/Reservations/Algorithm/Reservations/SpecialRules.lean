import Reservations.SpecialKeep

/-!
# Rows of special walls

* `paperSpecialFlows_walls`: when every child cell is a special wall of `W` or has cut at most
  `2 + η` (for instance under `specKeep`, by `special_child_cut`), entering columns are needed
  only at rows whose wall is a special wall.
* `Special.col_cost_le`: the auxiliary column of a special wall whose arm labels cost at most
  `μ` times the prices of its directions costs at most `J` times the sum of these prices.
* `rule_iii_special`: rule (iii) at one wall of any diagram with the virtual-tree properties.
  The flexible directions at the wall are joined by the auxiliary columns of special walls on a
  common split. The split condition of `rule_iii_advance` (each opposite cell lies inside the
  inner set or outside the outer set) follows from `opposite_side`; the remaining inputs are the
  retention conditions of rule (iii) (`nowit`, `big`), the admissibility of the listed inners and
  the column prices. One advance vector then covers every listed row of the wall.
-/
noncomputable section
namespace Reservations.Purchase.Offer
open Finset TSPGap Cover Cover.CycleTree Hierarchy Multi Wall Matrix Twins
open scoped Classical

variable {n : ℕ} {I P C Aux : Type} [PartialOrder P] [Fintype P] {V : P → Type}
  {H : Cells (Cities n) V} {F : Offer n I P C} {D : Diagram F H}

omit [Fintype P] in
/-- The opposite cell of a direction misses its designated head child. -/
theorem out_of_head {q : P} {w : V q} {i : I} {b : Bool} (head : H.child q w = D.design i b)
    {u : Cities n} (hu : u ∈ H.node (H.child q w)) : u ∉ D.region i (!b) := by
  rw [head] at hu
  exact Set.disjoint_left.mp (D.sides i b) (D.contained _ _ _ hu)

/-- The auxiliary column of a special wall costs at most `J` times the prices of its two
directions when its arm labels cost at most `μ` times these prices. -/
theorem Special.col_cost_le (sps : Aux → Special D) (c : Edge n → ℝ) (a : Aux) (s : I → ℝ)
    (cheap : ∀ b v, c s(((sps a).arm b v).1,((sps a).arm b v).2) ≤
      (Column.mu:ℝ) * s ((sps a).dir b).1) :
    Diagram.costs (F.withAux fun a => (sps a).col c) c (.inr a) ≤
      (Column.J:ℝ) * (s ((sps a).dir false).1 + s ((sps a).dir true).1) :=
  aux_cost_le (F := F) (aux := fun a => (sps a).col c) a _ _
    ((sps a).upper_le c (fun b => (Column.mu:ℝ) * s ((sps a).dir b).1) cheap false)
    ((sps a).upper_le c (fun b => (Column.mu:ℝ) * s ((sps a).dir b).1) cheap true)

omit [Fintype P] in
/-- The cities of a test whose outer set adds the wall `w` to its inner set. -/
theorem expand_insert_wall {q : P} {w : V q} {Z Z' : Finset (V q)} (h : Z' = insert w Z) :
    H.expand Z' = H.expand Z ∪ H.node (H.child q w) := by
  subst h
  unfold Cells.expand
  rw [biUnion_insert,union_comm]

/-- **Rule (iii) at one wall, with special-wall columns.** At the wall `w` of the node `q`, the
tests `Xs` add `w` to their inner sets, and their inner sets are admissible. The flexible
directions `dir j` are owned by `q` with designated head `w` and opposite cells `A j`. For every
ordered pair `j ≠ k` the special wall `ax j k` joins `dir j` to `dir k`. Under the retention
conditions of rule (iii) one advance vector covers every listed test, at cost at most
`base·e/2 + ∑ ex j · mass j`. -/
theorem rule_iii_special [Fintype C] [Fintype Aux] {x : Twins.Labels n} (hx : x ∈ subtourLP n)
    (root : Fin n) {z : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1) (vir : D.Virtual)
    {S : ∀ q, Finset (Test (V q))} (valid : ∀ q X, X ∈ S q → X.Valid (D.adj q))
    (sps : Aux → Special D) (c : Edge n → ℝ) (q : P) (w : V q)
    (hlast : Fin.last n ∉ H.node (H.child q w))
    (hD : cutSum (splitPoint x root) (H.node (H.child q w)) ≤ 3)
    (hD2 : 2 ≤ cutSum (splitPoint x root) (H.node (H.child q w)))
    (Xs : Finset ↥(S q)) (wallX : ∀ X ∈ Xs, X.val.outside = insert w X.val.inside)
    (side : ∀ X ∈ Xs, Admissible.Side (splitPoint x root) (H.node (H.child q w)) (Fin.last n)
      (H.expand X.val.inside))
    {ι : Type} [Fintype ι] [DecidableEq ι] (dir : ι → Dir I) (owner : ∀ j, F.owner (dir j).1 = q)
    (head : ∀ j, H.child q w = D.design (dir j).1 (dir j).2)
    (A : ι → Finset (Cities n))
    (hA : ∀ j, (↑(A j) : Set (Cities n)) = D.region (dir j).1 (!(dir j).2))
    (Ane : ∀ j, (A j).Nonempty) (mass : ι → ℝ) (mnn : ∀ j, 0 ≤ mass j)
    (nowit : ∀ X ∈ Xs,
      Admissible.missing (splitPoint x root) (H.node (H.child q w)) (H.expand X.val.inside) ≤
        ∑ j ∈ univ.filter (fun j => A j ⊆ H.expand X.val.inside), mass j ∧
      ((cutSum (splitPoint x root) (H.node (H.child q w)) - 2) -
          (cutSum (splitPoint x root) (H.expand X.val.inside) - 2)) / 2 ≤
        ∑ j ∈ univ.filter (fun j => A j ⊆ (H.node (H.child q w) ∪ H.expand X.val.inside)ᶜ), mass j)
    (big : cutSum (splitPoint x root) (H.node (H.child q w)) - 2 ≤ ∑ j, mass j)
    (ax : ι → ι → Aux)
    (hax : ∀ j k, j ≠ k → (sps (ax j k)).q = q ∧ (sps (ax j k)).dir false = dir j ∧
      (sps (ax j k)).dir true = dir k)
    (base : ℝ) (ex : ι → ℝ) (hb : 0 ≤ base) (hex : ∀ j, 0 ≤ ex j)
    (hw : ∀ j k, j ≠ k →
      Diagram.costs (F.withAux fun a => (sps a).col c) c (.inr (ax j k)) ≤ base + ex j + ex k) :
    ∃ v : C ⊕ Aux → ℝ, 0 ≤ v ∧
      (∀ X ∈ Xs, 1 ≤ incoming x root (PrimaryFlow.factor z) (H.expand X.val.inside)
          (H.expand X.val.outside) +
        (incidence S ((F.withAux fun a => (sps a).col c).arcs H)
          (F.withAux fun a => (sps a).col c).target *ᵥ v) (.inl ⟨q,X⟩)) ∧
      Diagram.costs (F.withAux fun a => (sps a).col c) c ⬝ᵥ v ≤
        base * ((cutSum (splitPoint x root) (H.node (H.child q w)) - 2) / 2) + ∑ j, ex j * mass j := by
  set rows : Finset (Rows S) := Xs.image fun X => (⟨q,X⟩ : Rows S) with hrows
  have mem_rows : ∀ r ∈ rows, ∃ X ∈ Xs, r = ⟨q,X⟩ := by
    intro r hr
    obtain ⟨X,hX,e⟩ := mem_image.mp hr
    exact ⟨X,hX,e.symm⟩
  have wallr : ∀ r ∈ rows, outer H r = inner H r ∪ H.node (H.child q w) := by
    intro r hr
    obtain ⟨X,hX,rfl⟩ := mem_rows r hr
    exact expand_insert_wall (wallX X hX)
  -- each opposite cell lies inside the inner set or outside the outer set of every listed test
  have split : ∀ r ∈ rows, ∀ j, A j ⊆ inner H r ∨ A j ⊆ (H.node (H.child q w) ∪ inner H r)ᶜ := by
    intro r hr j
    obtain ⟨X,hX,rfl⟩ := mem_rows r hr
    have hout := expand_insert_wall (H := H) (wallX X hX)
    have hcase : (∀ u ∈ D.region (dir j).1 (!(dir j).2), u ∈ H.expand X.val.inside) ∨
        (∀ u ∈ D.region (dir j).1 (!(dir j).2), u ∉ H.expand X.val.outside) := by
      have hq := owner j
      have hh := head j
      have hv := valid q X.val X.property
      have hw' := wallX X hX
      clear hout
      revert hh hv hw'
      generalize X.val = Y
      subst hq
      intro hh hv hw'
      exact opposite_side D vir hv hw' (fun u hu => out_of_head hh hu)
    rcases hcase with h|h
    · left
      intro u hu
      exact h u (by rw [← hA j]; exact hu)
    · right
      intro u hu
      rw [mem_compl]
      intro hmem
      apply h u (by rw [← hA j]; exact hu)
      change u ∈ H.expand X.val.outside
      rw [hout,union_comm]
      exact hmem
  obtain ⟨v,vnn,cover,costv⟩ := rule_iii_advance F (fun a => (sps a).col c) hx root hz q
    (H.node (H.child q w)) hlast hD hD2 rows
    (fun r hr => by obtain ⟨X,_,rfl⟩ := mem_rows r hr; rfl) wallr
    (fun r hr => by obtain ⟨X,hX,rfl⟩ := mem_rows r hr; exact side X hX)
    mass mnn A Ane split
    (fun r hr => by obtain ⟨X,hX,rfl⟩ := mem_rows r hr; exact nowit X hX) big ax
    (fun j k hjk => ((hax j k hjk).1).symm ▸ rfl)
    (fun j k hjk => by
      have h := (sps (ax j k)).head_mem c
      rw [(hax j k hjk).2.1,← hA j] at h
      exact h)
    (fun j k hjk => by
      have h := (sps (ax j k)).tail_mem c
      rw [(hax j k hjk).2.2,← hA k] at h
      exact h)
    base ex hb hex hw
  refine ⟨v,vnn,fun X hX => ?_,costv⟩
  exact cover ⟨q,X⟩ (mem_image_of_mem _ hX)

end Reservations.Purchase.Offer

namespace Reservations.Laminar
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open Purchase.Offer.Diagram Hierarchy Multi Wall Matrix
open scoped Classical
set_option maxHeartbeats 4000000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
variable (hn : 0 < n) {keep : Finset (Fin n) → Prop} {htop : keep univ} {hsingle : ∀ v, keep {v}}
  (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx) (hc : IsMetric c)
  {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀) (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T)
  (root : Fin n)

/-- **`OnFlows` with special walls, entering columns only at special walls.** When every child
cell is a special wall of `W` or has cut at most `2 + η`, the entering columns of
`paperSpecialFlows` are needed only at rows whose wall is a special wall. -/
theorem paperSpecialFlows_walls {tab : Retention.Table} {z : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1)
    {Aux : Type} [Fintype Aux]
    (sps : Aux → Special (paperDiag hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK
      hn2 hT root))
    (v : Columns (paperHeads hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT root)
      (fullLabels d C (T := T)) ⊕ Aux → ℝ) (vnn : 0 ≤ v)
    (R : Set (Rows (paperTests hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hn2
      hT root)))
    (covered : ∀ r ∈ R, 1 ≤ incoming x root (PrimaryFlow.factor z)
        (inner (Ret d hn keep htop hsingle).cells r) (outer (Ret d hn keep htop hsingle).cells r) +
      (incidence (paperTests hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hn2 hT root)
        (((paperOffer hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT root).withAux
          fun a => (sps a).col c).arcs (Ret d hn keep htop hsingle).cells)
        ((paperOffer hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT root).withAux
          fun a => (sps a).col c).target *ᵥ v) (.inl r))
    (wall : (Ret d hn keep htop hsingle).Node × Finset (Cities n) → ℝ) (wnn : ∀ k, 0 ≤ wall k)
    (W : Finset (Finset (Fin n)))
    (small : ∀ q (w : (Ret d hn keep htop hsingle).Child q),
      cutSum (splitPoint x root) (Family.lift w.val.val) ≤ 2 + Retention.eta z ∨ w.val.val ∈ W)
    (cand : ∀ r : Rows (paperTests hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK
        hn2 hT root), r ∉ R → r.snd.val.wallSize = 1 →
      (∃ Dw ∈ W, outer (Ret d hn keep htop hsingle).cells r \ inner (Ret d hn keep htop hsingle).cells r =
        Family.lift Dw) →
      2 + Retention.eta z < cutSum (splitPoint x root)
        (outer (Ret d hn keep htop hsingle).cells r \ inner (Ret d hn keep htop hsingle).cells r) →
      ∃ j, incidence (paperTests hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hn2
            hT root)
          (((paperOffer hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT root).withAux
            fun a => (sps a).col c).arcs (Ret d hn keep htop hsingle).cells)
          ((paperOffer hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT root).withAux
            fun a => (sps a).col c).target (.inl r) j = 1 ∧
        Diagram.costs ((paperOffer hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT
          root).withAux fun a => (sps a).col c) c j ≤
          wall (r.fst,outer (Ret d hn keep htop hsingle).cells r \
            inner (Ret d hn keep htop hsingle).cells r))
    (est : ((paperDiag hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hn2 hT
      root).withAux (paperOffer hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT root)
      (fun a => (sps a).col c)).ProjAt c)
    (final : (Column.J:ℝ) * (paperPool hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK
        hT root).loss ((C.fullPrescription T).links L hc hK).ledger.m +
      (∑ U ∈ PrimaryFlow.Program.tails (paperDiag hn (keep := keep) (htop := htop)
          (hsingle := hsingle) C L hc hK hn2 hT root),
        tailUnitPos (paperDiag hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hn2 hT
          root) (paperPool hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT root) U *
          PrimaryFlow.Program.volumeCap x root z U) +
      (∑ k ∈ allWallKeys (Ret d hn keep htop hsingle).cells
          (paperTests hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hn2 hT root),
        wall k * PrimaryFlow.Program.volumeCap x root z k.2) +
      Diagram.costs ((paperOffer hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT
        root).withAux fun a => (sps a).col c) c ⬝ᵥ v ≤ (Column.J:ℝ) * tab.value z) :
    OnFlows ((C.fullPrescription T).links L hc hK) tab z := by
  refine paperSpecialFlows hn C L hc hK hn2 hT root hz sps v vnn R covered wall wnn ?_ est final
  intro r hr one large
  refine cand r hr one ?_ large
  obtain ⟨q,X⟩ := r
  have valid := (all_with hn root _ _ hn2 hT hc q X.val).mp X.property
  obtain ⟨w,hw⟩ := wall_lift valid.1.sub one
  have hw' : outer (Ret d hn keep htop hsingle).cells ⟨q,X⟩ \
      inner (Ret d hn keep htop hsingle).cells ⟨q,X⟩ = Family.lift w.val.val := hw
  rcases small q w with h|h
  · exfalso
    rw [hw'] at large
    exact absurd h (not_le.mpr large)
  · exact ⟨w.val.val,h,hw'⟩

end Reservations.Laminar
