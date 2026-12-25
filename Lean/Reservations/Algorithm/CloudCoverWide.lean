import CloudCoverGuarantee
import Reservations.CloudRestoreWide
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Preserve the chosen rows and geometric diagram while pricing
the wide-wall candidates. -/
noncomputable section
namespace Reservations.Laminar.ChainWalls
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open Purchase.Offer.Diagram Hierarchy Multi Wall Matrix
open scoped Classical
open Paper.DirectedLP
set_option maxHeartbeats 4000000
set_option maxRecDepth 10800
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
variable (hn : 0 < n) {keep : Finset (Fin n) → Prop} {htop : keep univ} {hsingle : ∀ v, keep {v}}
  (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx) (hc : IsMetric c)
  {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀) (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T)
  (root : Fin n)
  {heads : Fin (Fintype.card C.Edge + (zeroEdges c T).card) → Heads (Ret d hn keep htop hsingle)}

theorem support_wide (norm : lpCost c x = 1) (hs : HeadSpec hn C heads)
    (A : PrimaryFlow (offer root heads (fullLabels d C (T := T))) x c
      ((C.fullPrescription T).links L hc hK).s)
    (cheap : ∀ l, 0 < A.weight l → Cover.p * twinCost c root s(l.2.1,l.2.2) ≤
      (Column.J:ℝ) * ((C.fullPrescription T).links L hc hK).s l.1.1)
    {tab : Retention.Table} {z : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1)
    (allow : Finset (Cities n) → ℝ)
    (permitted : ∀ U, PrimaryFlow.Permitted (headDiag hn C hc hn2 hT root hs) A z U (allow U))
    {Aux : Type} [Fintype Aux] (sps : Aux → Special (headDiag hn C hc hn2 hT root hs))
    (wall : (Ret d hn keep htop hsingle).Node × Finset (Cities n) → ℝ) (wnn : ∀ k, 0 ≤ wall k)
    (W : Finset (Finset (Fin n)))
    (small : ∀ q (w : (Ret d hn keep htop hsingle).Child q),
      cutSum (splitPoint x root) (Family.lift w.val.val) ≤ 2 + Retention.eta z ∨ w.val.val ∈ W)
    {m₂ m₃ : ℕ}
    (walls2 : Fin m₂ → RuleTwo (headDiag hn C hc hn2 hT root hs)
      (headTests hn C hc hn2 hT root hs) sps x c)
    (walls3 : Fin m₃ → WideWall (headDiag hn C hc hn2 hT root hs)
      (headTests hn C hc hn2 hT root hs) sps x c)
    (cover : ∀ D ∈ W,
      (∃ t, (walls2 t).w.val.val = D ∧ (walls2 t).price ≤ wall ((walls2 t).q,Family.lift D)) ∨
      (∃ t, (walls3 t).w.val.val = D))
    (final : (Column.J:ℝ) * A.loss ((C.fullPrescription T).links L hc hK).ledger.m +
      (∑ U ∈ PrimaryFlow.Program.tails (headDiag hn C hc hn2 hT root hs),
        tailUnitPos (headDiag hn C hc hn2 hT root hs) A U *
          allow U) +
      (∑ k ∈ allWallKeys (Ret d hn keep htop hsingle).cells (headTests hn C hc hn2 hT root hs),
        wall k * PrimaryFlow.Program.volumeCap x root z k.2) +
      ∑ t, (walls3 t).budget ≤ (Column.J:ℝ) * tab.value z) :
    Supported ((offer root heads (fullLabels d C (T := T))).withAux (fun a => (sps a).col c))
      (Ret d hn keep htop hsingle).cells (headTests hn C hc hn2 hT root hs) c
      (ceiling ((C.fullPrescription T).links L hc hK) tab z) := by
  have valid := fun q X (hX : X ∈ headTests hn C hc hn2 hT root hs q) =>
    (all_with hn root (fullLabels d C (T := T)) hs hn2 hT hc q X).mp hX
  have vir := diagramWith_virtual hn root (fullLabels d C (T := T)) hs hn2 hT hc
  obtain ⟨v,vnn,cov,costv⟩ := rules_wide_advance walls3 hx hz vir valid
  refine support_splits (a:=(C.fullPrescription T).links L hc hK) (tab:=tab) hc norm hz
    (headDiag hn C hc hn2 hT root hs) sps (diagramWith_nested hn root _ hs hn2 hT hc)
    (all_with hn root _ hs hn2 hT hc) (good_gen hn root L hc hK hT) A
    (offer_extra_unique root _ _ c) vir v vnn
    ({r | ∃ t, r ∈ (walls3 t).rows} ∪ {r | 1 ≤ incoming x root (PrimaryFlow.factor z)
      (inner (Ret d hn keep htop hsingle).cells r) (outer (Ret d hn keep htop hsingle).cells r)})
    ?_ (tailUnitPos _ _) (tailUnitPos_nonneg _ _) allow permitted
      (tailUnitPos_price _ _ cheap) wall wnn ?_ ?_
  · rintro r (⟨t,ht⟩|hr)
    · have h := cov t r ht
      simp only [Matrix.mulVec,dotProduct]
      convert h using 3
      congr!
    · have h1 : 1 ≤ incoming x root (PrimaryFlow.factor z)
          (inner (Ret d hn keep htop hsingle).cells r) (outer (Ret d hn keep htop hsingle).cells r) :=
        hr
      refine le_add_of_le_of_nonneg h1 ?_
      apply sum_nonneg
      intro j _
      refine mul_nonneg ?_ (vnn j)
      beta_reduce
      convert incidence_nonneg (headTests hn C hc hn2 hT root hs)
        ((offer root heads (fullLabels d C (T := T))).withAux fun a => (sps a).col c) (.inl r) j
        <;> rfl
  · intro r hr one large
    have short : incoming x root (PrimaryFlow.factor z) (inner (Ret d hn keep htop hsingle).cells r)
        (outer (Ret d hn keep htop hsingle).cells r) < 1 := by
      by_contra h
      exact hr (Or.inr (not_lt.mp h))
    obtain ⟨q,X⟩ := r
    obtain ⟨w,hw⟩ := wall_lift (valid q X.val X.property).1.sub one
    have key : outer (Ret d hn keep htop hsingle).cells ⟨q,X⟩ \
        inner (Ret d hn keep htop hsingle).cells ⟨q,X⟩ = Family.lift w.val.val := hw
    have mem : w.val.val ∈ W := (small q w).resolve_left (by rwa [key,← not_le] at large)
    have parent : ∀ q' (w' : (Ret d hn keep htop hsingle).Child q'),
        w'.val.val = w.val.val → q = q' := by
      intro q' w' h
      apply (Ret d hn keep htop hsingle).parent_unique w.2
      rw [show w.val = w'.val from Subtype.ext h.symm]
      exact w'.2
    rcases cover _ mem with ⟨t,h,hp⟩|⟨t,h⟩
    · have eq := parent _ (walls2 t).w h
      obtain ⟨j,hj,hcost⟩ := (walls2 t).cand hx hz valid ⟨q,X⟩ eq
        (key.trans (congrArg Family.lift h.symm)) one short
      refine ⟨j,by convert hj <;> rfl,hcost.trans ?_⟩
      change (walls2 t).price ≤ wall (q,outer (Ret d hn keep htop hsingle).cells ⟨q,X⟩ \
        inner (Ret d hn keep htop hsingle).cells ⟨q,X⟩)
      rw [key]
      exact hp.trans (congrArg (fun a => wall (a,Family.lift w.val.val)) eq).ge
    · exact absurd (Or.inl ⟨t,(walls3 t).mem_rows hx hz valid ⟨q,X⟩ (parent _ (walls3 t).w h)
        (key.trans (congrArg Family.lift h.symm)) one short⟩) hr
  · have hcv : Diagram.costs ((offer root heads (fullLabels d C (T := T))).withAux
        fun a => (sps a).col c) c ⬝ᵥ v ≤ ∑ t, (walls3 t).budget := costv
    show (Column.J:ℝ) * A.loss ((C.fullPrescription T).links L hc hK).ledger.m +
      (∑ U ∈ PrimaryFlow.Program.tails (headDiag hn C hc hn2 hT root hs),
        tailUnitPos (headDiag hn C hc hn2 hT root hs) A U *
          allow U) +
      (∑ k ∈ allWallKeys (Ret d hn keep htop hsingle).cells (headTests hn C hc hn2 hT root hs),
        wall k * PrimaryFlow.Program.volumeCap x root z k.2) +
      Diagram.costs ((offer root heads (fullLabels d C (T := T))).withAux
        fun a => (sps a).col c) c ⬝ᵥ v ≤ (Column.J:ℝ) * tab.value z
    exact (add_le_add le_rfl hcv).trans final

end Reservations.Laminar.ChainWalls

#print axioms Reservations.Laminar.ChainWalls.support_wide
