import Reservations.SpecialAssemble

/-!
# `OnFlows` on the paper's threshold diagram with rule (i) special walls

* `paperSpecialFlows_short`: rows whose incoming mass alone reaches one need nothing, so entering
  columns are needed only at deficient rows (incoming mass below one) of special walls that the
  advance vector leaves uncovered.
* `paperRuleOneFlows`: `OnFlows` when every large wall row of a special wall belongs to a rule (i)
  wall (`RuleOne`) whose price is at most the wall price, and rule (iii) walls are covered by an
  advance vector (for instance from `rule_iii_special` and `advance_union`). What remains is the
  signed input and the scalar inequality.
-/
noncomputable section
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

/-- **Entering columns only at deficient rows.** As `paperSpecialFlows_walls`, but rows whose
incoming mass reaches one are covered automatically. -/
theorem paperSpecialFlows_short {tab : Retention.Table} {z : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1)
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
      incoming x root (PrimaryFlow.factor z)
        (inner (Ret d hn keep htop hsingle).cells r) (outer (Ret d hn keep htop hsingle).cells r) < 1 →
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
  refine paperSpecialFlows_walls hn C L hc hK hn2 hT root hz sps v vnn
    (R ∪ {r | 1 ≤ incoming x root (PrimaryFlow.factor z)
      (inner (Ret d hn keep htop hsingle).cells r) (outer (Ret d hn keep htop hsingle).cells r)})
    ?_ wall wnn W small ?_ est final
  · rintro r (hr|hr)
    · exact covered r hr
    · have nn : 0 ≤ (incidence (paperTests hn (keep := keep) (htop := htop) (hsingle := hsingle) C L
          hc hK hn2 hT root)
          (((paperOffer hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT
            root).withAux fun a => (sps a).col c).arcs (Ret d hn keep htop hsingle).cells)
          ((paperOffer hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT
            root).withAux fun a => (sps a).col c).target *ᵥ v) (.inl r) :=
        by
          apply sum_nonneg
          intro j _
          apply mul_nonneg _ (vnn j)
          convert incidence_nonneg (paperTests hn (keep := keep) (htop := htop) (hsingle := hsingle)
            C L hc hK hn2 hT root) ((paperOffer hn (keep := keep) (htop := htop) (hsingle := hsingle)
            C L hc hK hT root).withAux fun a => (sps a).col c) (.inl r) j
      have h1 : 1 ≤ incoming x root (PrimaryFlow.factor z)
          (inner (Ret d hn keep htop hsingle).cells r) (outer (Ret d hn keep htop hsingle).cells r) := hr
      linarith
  · intro r hr one hw large
    refine cand r (fun h => hr (Or.inl h)) one hw large ?_
    by_contra h
    exact hr (Or.inr (not_lt.mp h))

/-- **`OnFlows` with rule (i) special walls.** Every large wall row of a special wall that the
advance vector leaves uncovered belongs to a rule (i) wall whose price is at most the wall price.
What remains is the signed input and the scalar inequality. -/
theorem paperRuleOneFlows {tab : Retention.Table} {z : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1)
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
    {m : ℕ} (walls : Fin m → RuleOne (paperDiag hn (keep := keep) (htop := htop) (hsingle := hsingle)
      C L hc hK hn2 hT root) (paperPool hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc
      hK hT root) sps)
    (assign : ∀ r : Rows (paperTests hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK
        hn2 hT root), r ∉ R → r.snd.val.wallSize = 1 →
      (∃ Dw ∈ W, outer (Ret d hn keep htop hsingle).cells r \ inner (Ret d hn keep htop hsingle).cells r =
        Family.lift Dw) →
      2 + Retention.eta z < cutSum (splitPoint x root)
        (outer (Ret d hn keep htop hsingle).cells r \ inner (Ret d hn keep htop hsingle).cells r) →
      ∃ t, r.fst = (walls t).q ∧
        outer (Ret d hn keep htop hsingle).cells r \ inner (Ret d hn keep htop hsingle).cells r =
          (Ret d hn keep htop hsingle).cells.node
            ((Ret d hn keep htop hsingle).cells.child (walls t).q (walls t).w) ∧
        (walls t).price ≤ wall (r.fst,outer (Ret d hn keep htop hsingle).cells r \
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
  refine paperSpecialFlows_short hn C L hc hK hn2 hT root hz sps v vnn R covered wall wnn W small
    ?_ est final
  intro r hr one hw large short
  obtain ⟨t,hq,hwall,hprice⟩ := assign r hr one hw large
  obtain ⟨j,hj,hcost⟩ := (walls t).cand hx hz (diagramWith_virtual hn root _ _ hn2 hT hc)
    (fun q X hX => (all_with hn root _ _ hn2 hT hc q X).mp hX) r hq hwall one short
  exact ⟨j,by convert hj,hcost.trans hprice⟩

end Reservations.Laminar
