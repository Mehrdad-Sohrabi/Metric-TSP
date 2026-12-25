import Reservations.SpecialRegion
import Reservations.SpecialAssembly

/-!
# `OnFlows` on the paper's threshold diagram with special walls

The threshold diagram with the paper's heads and pool (`PaperHeads`) is extended by the
auxiliary columns of a family of special walls (`SpecialSplit`, `SpecialRegion`).

* `offer_extra_unique`: the threshold offer has one extra per arc.
* `paperSpecialFlows`: `OnFlows` for the extended diagram, for any retention. All data of the
  threshold diagram are discharged as in `paperFlows`. What remains: the special walls, an
  advance vector covering a set of rows, an entering column of bounded price at every other
  large deficient row, the signed input and the scalar inequality.
* `specKeep`: the initial retention together with a set `W` of special walls;
  `special_child_cut`: every child cell is then a special wall or has cut at most `2 + η`.
* `specialFlows`: under `specKeep`, entering columns are needed only at rows whose wall is a
  special wall.
-/
noncomputable section
namespace Reservations.Laminar
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open scoped Classical
set_option maxHeartbeats 4000000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}

/-- Two extras of the threshold offer with the same arc are the same column, so they cost the
same. -/
theorem offer_extra_unique {L' : Family n} {count : ℕ} (root : Fin n)
    (heads : Fin count → Heads L') (labels : Fin count → Finset (Label n)) (c' : Edge n → ℝ) :
    ∀ j j', (offer root heads labels).scope j = .extra → (offer root heads labels).scope j' = .extra →
      (offer root heads labels).edge j = (offer root heads labels).edge j' →
      Diagram.costs (offer root heads labels) c' j = Diagram.costs (offer root heads labels) c' j' := by
  rintro (p|q) (p'|q') h h' e
  · simp [Offer.scope,offer] at h
  · simp [Offer.scope,offer] at h
  · simp [Offer.scope,offer] at h'
  · have hq : q = q' := e
    subst hq
    rfl

section Keep

/-- The initial retention together with a set `W` of special walls. -/
def specKeep (x : Vec n) (root : Fin n) (η : ℝ) (W : Finset (Finset (Fin n)))
    (D : Finset (Fin n)) : Prop :=
  initKeep x root η D ∨ D ∈ W

theorem specKeep_top (x : Vec n) (root : Fin n) (η : ℝ) (W : Finset (Finset (Fin n))) :
    specKeep x root η W univ := .inl (initKeep_top x root η)

theorem specKeep_single (x : Vec n) (root : Fin n) (η : ℝ) (W : Finset (Finset (Fin n)))
    (v : Fin n) : specKeep x root η W {v} := .inl (initKeep_single x root η v)

variable (hn : 0 < n)

/-- With special walls, every child cell is a special wall or has cut at most `2 + η`. -/
theorem special_child_cut (hxs : x ∈ subtourLP n) (root : Fin n) {η : ℝ} (hη : 0 ≤ η)
    (W : Finset (Finset (Fin n)))
    (q : (Ret d hn (specKeep x root η W) (specKeep_top x root η W)
      (specKeep_single x root η W)).Node)
    (w : (Ret d hn (specKeep x root η W) (specKeep_top x root η W)
      (specKeep_single x root η W)).Child q) :
    cutSum (splitPoint x root) (Family.lift w.val.val) ≤ 2 + η ∨ w.val.val ∈ W := by
  have hk := ((Family.mem_restrict _).mp w.val.2).2
  have lt := (Ret d hn (specKeep x root η W) (specKeep_top x root η W)
    (specKeep_single x root η W)).lt_iff.mp
    ((Ret d hn (specKeep x root η W) (specKeep_top x root η W)
      (specKeep_single x root η W)).mem_children.mp w.2).1
  rcases hk with hk|hk
  · left
    rcases hk with h|⟨v,hv⟩|⟨_,hcut⟩
    · exfalso
      rw [h] at lt
      exact lt.2 (subset_univ _)
    · rw [hv]
      have hl : Family.lift ({v} : Finset (Fin n)) = {v.castSucc} := by
        simp [Family.lift]
      rw [hl,(split_feasible hxs root).2.1 v.castSucc]
      linarith
    · exact hcut
  · exact .inr hk

end Keep

section Flows
open Purchase.Offer.Diagram Hierarchy Multi Wall Matrix

variable (hn : 0 < n) {keep : Finset (Fin n) → Prop} {htop : keep univ} {hsingle : ∀ v, keep {v}}
  (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx) (hc : IsMetric c)
  {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀) (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T)
  (root : Fin n)

/-- The paper's threshold offer. -/
abbrev paperOffer :=
  offer root (paperHeads hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT root)
    (fullLabels d C (T := T))

/-- The paper's threshold diagram. -/
abbrev paperDiag :=
  diagramWith hn root (fullLabels d C (T := T))
    (paperHeads_spec hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT root) hn2 hT hc

/-- The valid tests of the paper's threshold diagram. -/
abbrev paperTests :=
  testsWith hn root (fullLabels d C (T := T))
    (paperHeads_spec hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT root) hn2 hT hc

/-- **`OnFlows` with special walls on the paper's threshold diagram**, for any retention. The
diagram is extended by the auxiliary columns of the special walls `sps`. The advance vector `v`
covers the rows in `R`; every other row with one wall child of cut above `2 + η` has an entering
column of price at most its wall price. What remains is the signed input and the scalar
inequality. -/
theorem paperSpecialFlows {tab : Retention.Table} {z : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1)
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
    (cand : ∀ r : Rows (paperTests hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK
        hn2 hT root), r ∉ R → r.snd.val.wallSize = 1 →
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
    OnFlows ((C.fullPrescription T).links L hc hK) tab z :=
  OnFlows.special hz (paperDiag hn C L hc hK hn2 hT root) sps
    (offer_no_aux root _ _) (diagramWith_nested hn root _ _ hn2 hT hc)
    (C.full_count hn hc hT) (all_with hn root _ _ hn2 hT hc) (good_gen hn root L hc hK hT)
    (C.full_off L hc hT hK)
    (spanning_gen hn root _ L hc hK (paperHeads_spec hn C L hc hK hT root) hT)
    (paperPool hn C L hc hK hT root) (offer_extra_unique root _ _ c) est
    (diagramWith_virtual hn root _ _ hn2 hT hc) v vnn R covered
    (tailUnitPos _ _) (tailUnitPos_nonneg _ _)
    (tailUnitPos_price _ _ (paperPool_cheap hn C L hc hK hT root)) wall wnn cand final

end Flows

end Reservations.Laminar
