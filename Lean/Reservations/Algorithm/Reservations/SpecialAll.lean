import Reservations.SpecialThree

/-!
# `OnFlows` on the paper's threshold diagram with all three retention rules

`paperAllRulesFlows`: the threshold diagram with the paper's heads and pool, extended by the
auxiliary columns of the special walls, satisfies `OnFlows` when

* every child cell is a special wall of `W` or has cut at most `2 + η` (for `specKeep`, by
  `special_child_cut`);
* every large wall row of a special wall belongs to a rule (i) wall (`RuleOne`), a rule (ii) wall
  (`RuleTwo`) or a rule (iii) wall (`RuleThreeWall`), with the rule (i) and (ii) prices at most the
  wall price;
* the signed input holds, and the scalar inequality holds with the rule (iii) budgets
  `base·(e/2) + ∑ ex·mass` added.

The rule (iii) walls are bought in advance (`rules_advance`); deficient rows of rule (iii) walls are
then covered (`RuleThreeWall.mem_rows`), and deficient rows of rule (i) and (ii) walls get entering
columns (`RuleOne.cand`, `RuleTwo.cand`).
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

/-- **`OnFlows` with special walls of all three rules.** -/
theorem paperAllRulesFlows {tab : Retention.Table} {z : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1)
    {Aux : Type} [Fintype Aux]
    (sps : Aux → Special (paperDiag hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK
      hn2 hT root))
    (wall : (Ret d hn keep htop hsingle).Node × Finset (Cities n) → ℝ) (wnn : ∀ k, 0 ≤ wall k)
    (W : Finset (Finset (Fin n)))
    (small : ∀ q (w : (Ret d hn keep htop hsingle).Child q),
      cutSum (splitPoint x root) (Family.lift w.val.val) ≤ 2 + Retention.eta z ∨ w.val.val ∈ W)
    {m₁ m₂ m₃ : ℕ}
    (walls1 : Fin m₁ → RuleOne (paperDiag hn (keep := keep) (htop := htop) (hsingle := hsingle)
      C L hc hK hn2 hT root) (paperPool hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc
      hK hT root) sps)
    (walls2 : Fin m₂ → RuleTwo (paperDiag hn (keep := keep) (htop := htop) (hsingle := hsingle)
      C L hc hK hn2 hT root) (paperTests hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc
      hK hn2 hT root) sps x c)
    (walls3 : Fin m₃ → RuleThreeWall (paperDiag hn (keep := keep) (htop := htop)
      (hsingle := hsingle) C L hc hK hn2 hT root) (paperTests hn (keep := keep) (htop := htop)
      (hsingle := hsingle) C L hc hK hn2 hT root) sps x c)
    (assign : ∀ r : Rows (paperTests hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK
        hn2 hT root), r.snd.val.wallSize = 1 →
      (∃ Dw ∈ W, outer (Ret d hn keep htop hsingle).cells r \ inner (Ret d hn keep htop hsingle).cells r =
        Family.lift Dw) →
      2 + Retention.eta z < cutSum (splitPoint x root)
        (outer (Ret d hn keep htop hsingle).cells r \ inner (Ret d hn keep htop hsingle).cells r) →
      (∃ t, r.fst = (walls1 t).q ∧
        outer (Ret d hn keep htop hsingle).cells r \ inner (Ret d hn keep htop hsingle).cells r =
          (Ret d hn keep htop hsingle).cells.node
            ((Ret d hn keep htop hsingle).cells.child (walls1 t).q (walls1 t).w) ∧
        (walls1 t).price ≤ wall (r.fst,outer (Ret d hn keep htop hsingle).cells r \
          inner (Ret d hn keep htop hsingle).cells r)) ∨
      (∃ t, r.fst = (walls2 t).q ∧
        outer (Ret d hn keep htop hsingle).cells r \ inner (Ret d hn keep htop hsingle).cells r =
          (Ret d hn keep htop hsingle).cells.node
            ((Ret d hn keep htop hsingle).cells.child (walls2 t).q (walls2 t).w) ∧
        (walls2 t).price ≤ wall (r.fst,outer (Ret d hn keep htop hsingle).cells r \
          inner (Ret d hn keep htop hsingle).cells r)) ∨
      (∃ t, r.fst = (walls3 t).q ∧
        outer (Ret d hn keep htop hsingle).cells r \ inner (Ret d hn keep htop hsingle).cells r =
          (Ret d hn keep htop hsingle).cells.node
            ((Ret d hn keep htop hsingle).cells.child (walls3 t).q (walls3 t).w)))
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
      ∑ t, (walls3 t).budget ≤ (Column.J:ℝ) * tab.value z) :
    OnFlows ((C.fullPrescription T).links L hc hK) tab z := by
  have valid := fun q X (hX : X ∈ paperTests hn (keep := keep) (htop := htop) (hsingle := hsingle)
      C L hc hK hn2 hT root q) => (all_with hn root _ _ hn2 hT hc q X).mp hX
  have vir := diagramWith_virtual hn root (fullLabels d C (T := T))
    (paperHeads_spec hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT root) hn2 hT hc
  obtain ⟨v,vnn,cov,costv⟩ := rules_advance walls3 hx hz vir valid
  refine paperSpecialFlows_short hn C L hc hK hn2 hT root hz sps v vnn
    {r | ∃ t, r ∈ (walls3 t).rows} ?_ wall wnn W small ?_ est ?_
  · rintro r ⟨t,ht⟩
    have h := cov t r ht
    simp only [Matrix.mulVec,dotProduct]
    convert h using 3
    · rfl
    · congr!
  · intro r hr one hw large short
    rcases assign r one hw large with ⟨t,hq,hwall,hprice⟩|⟨t,hq,hwall,hprice⟩|⟨t,hq,hwall⟩
    · obtain ⟨j,hj,hcost⟩ := (walls1 t).cand hx hz vir valid r hq hwall one short
      exact ⟨j,by convert hj,hcost.trans hprice⟩
    · obtain ⟨j,hj,hcost⟩ := (walls2 t).cand hx hz valid r hq hwall one short
      exact ⟨j,by convert hj,hcost.trans hprice⟩
    · exact absurd ⟨t,(walls3 t).mem_rows hx hz valid r hq hwall one short⟩ hr
  · have hcv : Diagram.costs ((paperOffer hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc
        hK hT root).withAux fun a => (sps a).col c) c ⬝ᵥ v ≤ ∑ t, (walls3 t).budget := costv
    linarith
