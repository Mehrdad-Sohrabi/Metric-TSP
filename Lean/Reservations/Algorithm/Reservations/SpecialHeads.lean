import Reservations.SpecialNeed
import Reservations.ChainHeads
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Special walls for any designated heads, and the downward process with the chain heads

`paperAllRulesFlows` is stated for the heads `paperHeads`. Its proof only uses that the heads
satisfy `HeadSpec` and that the pool's positive labels are cheap. Here it is restated for any
heads `heads` with `hs : HeadSpec hn C heads` and any pool `A` with cheap positive labels
(`headsAllRulesFlows`), so that the worker A's chain heads (`chainHeads`, `chainPool`), which follow
the draft's largest-share chain and stop at the first retained cell `A*`, can be used.

`headsCoverFlows` replaces the row-by-row assignment of large special-wall rows to certificates by
one certificate per special wall (`cover`): a row's wall child determines its node, since a member
is a child of at most one member (`Family.parent_unique`).

For the downward retention process (`RetentionProcess`), heads and pools are given for every
retention (`headsOf`, `poolOf'`). `headNeedOf` is the threshold need with special walls on the
diagram of those heads, `headNeed_table` its table (the retention of the process is constant
between breakpoints), and `procHeadsFlows` gives `OnFlows` at every threshold on the process
retention from a dominating table and one certificate per special wall of the process.
`procChainFlows` instantiates this with the chain heads and the chain pool.
-/
noncomputable section
namespace Reservations.Laminar
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open Purchase.Offer.Diagram Hierarchy Multi Wall Matrix
open scoped Classical
set_option maxHeartbeats 4000000

namespace Family
variable {n : ℕ} (L : Family n)

/-- **A member is a child of at most one member.** -/
theorem parent_unique {p p' d : L.Node} (h : d ∈ L.children p) (h' : d ∈ L.children p') :
    p = p' := by
  obtain ⟨lt,mx⟩ := L.mem_children.mp h
  obtain ⟨lt',mx'⟩ := L.mem_children.mp h'
  rcases L.laminar _ p.2 _ p'.2 with hs|hs|hs
  · rcases (show p ≤ p' from hs).eq_or_lt with e|e
    · exact e
    · exact absurd e (mx' p lt)
  · rcases (show p' ≤ p from hs).eq_or_lt with e|e
    · exact e.symm
    · exact absurd e (mx p' lt')
  · exfalso
    obtain ⟨v,hv⟩ := L.ne _ d.2
    exact disjoint_left.mp hs (L.le_iff.mp lt.le hv) (L.le_iff.mp lt'.le hv)

theorem lift_injective : Function.Injective (lift : Finset (Fin n) → Finset (Fin (n+1))) := by
  intro s t h
  unfold lift at h
  exact Finset.map_injective _ h

end Family

section Heads
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
variable (hn : 0 < n) {keep : Finset (Fin n) → Prop} {htop : keep univ} {hsingle : ∀ v, keep {v}}
  (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx) (hc : IsMetric c)
  {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀) (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T)
  (root : Fin n)
  {heads : Fin (Fintype.card C.Edge + (zeroEdges c T).card) → Heads (Ret d hn keep htop hsingle)}

/-- The threshold diagram of any heads satisfying the specification. -/
abbrev headDiag (hs : HeadSpec hn C heads) :=
  diagramWith hn root (fullLabels d C (T := T)) hs hn2 hT hc

/-- The valid tests of that diagram. -/
abbrev headTests (hs : HeadSpec hn C heads) :=
  testsWith hn root (fullLabels d C (T := T)) hs hn2 hT hc

/-- **`OnFlows` with special walls of all three rules, for any heads.** As `paperAllRulesFlows`,
for heads satisfying `HeadSpec` and a pool whose positive labels are cheap. -/
theorem headsAllRulesFlows (hs : HeadSpec hn C heads)
    (A : PrimaryFlow (offer root heads (fullLabels d C (T := T))) x c
      ((C.fullPrescription T).links L hc hK).s)
    (cheap : ∀ l, 0 < A.weight l → Cover.p * twinCost c root s(l.2.1,l.2.2) ≤
      (Column.J:ℝ) * ((C.fullPrescription T).links L hc hK).s l.1.1)
    {tab : Retention.Table} {z : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1)
    {Aux : Type} [Fintype Aux] (sps : Aux → Special (headDiag hn C hc hn2 hT root hs))
    (wall : (Ret d hn keep htop hsingle).Node × Finset (Cities n) → ℝ) (wnn : ∀ k, 0 ≤ wall k)
    (W : Finset (Finset (Fin n)))
    (small : ∀ q (w : (Ret d hn keep htop hsingle).Child q),
      cutSum (splitPoint x root) (Family.lift w.val.val) ≤ 2 + Retention.eta z ∨ w.val.val ∈ W)
    {m₁ m₂ m₃ : ℕ}
    (walls1 : Fin m₁ → RuleOne (headDiag hn C hc hn2 hT root hs) A sps)
    (walls2 : Fin m₂ → RuleTwo (headDiag hn C hc hn2 hT root hs)
      (headTests hn C hc hn2 hT root hs) sps x c)
    (walls3 : Fin m₃ → RuleThreeWall (headDiag hn C hc hn2 hT root hs)
      (headTests hn C hc hn2 hT root hs) sps x c)
    (assign : ∀ r : Rows (headTests hn C hc hn2 hT root hs), r.snd.val.wallSize = 1 →
      (∃ Dw ∈ W, outer (Ret d hn keep htop hsingle).cells r \
        inner (Ret d hn keep htop hsingle).cells r = Family.lift Dw) →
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
    (est : ((headDiag hn C hc hn2 hT root hs).withAux (offer root heads (fullLabels d C (T := T)))
      (fun a => (sps a).col c)).ProjAt c)
    (final : (Column.J:ℝ) * A.loss ((C.fullPrescription T).links L hc hK).ledger.m +
      (∑ U ∈ PrimaryFlow.Program.tails (headDiag hn C hc hn2 hT root hs),
        tailUnitPos (headDiag hn C hc hn2 hT root hs) A U *
          PrimaryFlow.Program.volumeCap x root z U) +
      (∑ k ∈ allWallKeys (Ret d hn keep htop hsingle).cells (headTests hn C hc hn2 hT root hs),
        wall k * PrimaryFlow.Program.volumeCap x root z k.2) +
      ∑ t, (walls3 t).budget ≤ (Column.J:ℝ) * tab.value z) :
    OnFlows ((C.fullPrescription T).links L hc hK) tab z := by
  have valid := fun q X (hX : X ∈ headTests hn C hc hn2 hT root hs q) =>
    (all_with hn root (fullLabels d C (T := T)) hs hn2 hT hc q X).mp hX
  have vir := diagramWith_virtual hn root (fullLabels d C (T := T)) hs hn2 hT hc
  obtain ⟨v,vnn,cov,costv⟩ := rules_advance walls3 hx hz vir valid
  refine OnFlows.special hz (headDiag hn C hc hn2 hT root hs) sps (offer_no_aux root _ _)
    (diagramWith_nested hn root _ hs hn2 hT hc) (C.full_count hn hc hT)
    (all_with hn root _ hs hn2 hT hc) (good_gen hn root L hc hK hT) (C.full_off L hc hT hK)
    (spanning_gen hn root _ L hc hK hs hT) A (offer_extra_unique root _ _ c) est vir v vnn
    ({r | ∃ t, r ∈ (walls3 t).rows} ∪ {r | 1 ≤ incoming x root (PrimaryFlow.factor z)
      (inner (Ret d hn keep htop hsingle).cells r) (outer (Ret d hn keep htop hsingle).cells r)})
    ?_ (tailUnitPos _ _) (tailUnitPos_nonneg _ _) (tailUnitPos_price _ _ cheap) wall wnn ?_ ?_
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
    have hwall : ∃ Dw ∈ W, outer (Ret d hn keep htop hsingle).cells r \
        inner (Ret d hn keep htop hsingle).cells r = Family.lift Dw := by
      obtain ⟨q,X⟩ := r
      have hv := valid q X.val X.property
      obtain ⟨w,hw⟩ := wall_lift hv.1.sub one
      have hw' : outer (Ret d hn keep htop hsingle).cells ⟨q,X⟩ \
          inner (Ret d hn keep htop hsingle).cells ⟨q,X⟩ = Family.lift w.val.val := hw
      rcases small q w with h|h
      · exfalso
        rw [hw'] at large
        exact absurd h (not_le.mpr large)
      · exact ⟨w.val.val,h,hw'⟩
    rcases assign r one hwall large with ⟨t,hq,hw,hprice⟩|⟨t,hq,hw,hprice⟩|⟨t,hq,hw⟩
    · obtain ⟨j,hj,hcost⟩ := (walls1 t).cand hx hz vir valid r hq hw one short
      exact ⟨j,by convert hj <;> rfl,hcost.trans hprice⟩
    · obtain ⟨j,hj,hcost⟩ := (walls2 t).cand hx hz valid r hq hw one short
      exact ⟨j,by convert hj <;> rfl,hcost.trans hprice⟩
    · exact absurd (Or.inl ⟨t,(walls3 t).mem_rows hx hz valid r hq hw one short⟩) hr
  · have hcv : Diagram.costs ((offer root heads (fullLabels d C (T := T))).withAux
        fun a => (sps a).col c) c ⬝ᵥ v ≤ ∑ t, (walls3 t).budget := costv
    show (Column.J:ℝ) * A.loss ((C.fullPrescription T).links L hc hK).ledger.m +
      (∑ U ∈ PrimaryFlow.Program.tails (headDiag hn C hc hn2 hT root hs),
        tailUnitPos (headDiag hn C hc hn2 hT root hs) A U *
          PrimaryFlow.Program.volumeCap x root z U) +
      (∑ k ∈ allWallKeys (Ret d hn keep htop hsingle).cells (headTests hn C hc hn2 hT root hs),
        wall k * PrimaryFlow.Program.volumeCap x root z k.2) +
      Diagram.costs ((offer root heads (fullLabels d C (T := T))).withAux
        fun a => (sps a).col c) c ⬝ᵥ v ≤ (Column.J:ℝ) * tab.value z
    linarith

/-- **`OnFlows` with one certificate per special wall, for any heads.** Every special wall `D`
of `W` carries a certificate of rule (i), (ii) or (iii) whose wall is `D`, with the rule (i) and
(ii) prices bounded by the wall price. A large row of a special wall is then assigned to the
certificate of its wall: the row's node is the parent of the wall (`Family.parent_unique`). -/
theorem headsCoverFlows (hs : HeadSpec hn C heads)
    (A : PrimaryFlow (offer root heads (fullLabels d C (T := T))) x c
      ((C.fullPrescription T).links L hc hK).s)
    (cheap : ∀ l, 0 < A.weight l → Cover.p * twinCost c root s(l.2.1,l.2.2) ≤
      (Column.J:ℝ) * ((C.fullPrescription T).links L hc hK).s l.1.1)
    {tab : Retention.Table} {z : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1)
    {Aux : Type} [Fintype Aux] (sps : Aux → Special (headDiag hn C hc hn2 hT root hs))
    (wall : (Ret d hn keep htop hsingle).Node × Finset (Cities n) → ℝ) (wnn : ∀ k, 0 ≤ wall k)
    (W : Finset (Finset (Fin n)))
    (small : ∀ q (w : (Ret d hn keep htop hsingle).Child q),
      cutSum (splitPoint x root) (Family.lift w.val.val) ≤ 2 + Retention.eta z ∨ w.val.val ∈ W)
    {m₁ m₂ m₃ : ℕ}
    (walls1 : Fin m₁ → RuleOne (headDiag hn C hc hn2 hT root hs) A sps)
    (walls2 : Fin m₂ → RuleTwo (headDiag hn C hc hn2 hT root hs)
      (headTests hn C hc hn2 hT root hs) sps x c)
    (walls3 : Fin m₃ → RuleThreeWall (headDiag hn C hc hn2 hT root hs)
      (headTests hn C hc hn2 hT root hs) sps x c)
    (cover : ∀ D ∈ W,
      (∃ t, (walls1 t).w.val.val = D ∧ (walls1 t).price ≤ wall ((walls1 t).q,Family.lift D)) ∨
      (∃ t, (walls2 t).w.val.val = D ∧ (walls2 t).price ≤ wall ((walls2 t).q,Family.lift D)) ∨
      (∃ t, (walls3 t).w.val.val = D))
    (est : ((headDiag hn C hc hn2 hT root hs).withAux (offer root heads (fullLabels d C (T := T)))
      (fun a => (sps a).col c)).ProjAt c)
    (final : (Column.J:ℝ) * A.loss ((C.fullPrescription T).links L hc hK).ledger.m +
      (∑ U ∈ PrimaryFlow.Program.tails (headDiag hn C hc hn2 hT root hs),
        tailUnitPos (headDiag hn C hc hn2 hT root hs) A U *
          PrimaryFlow.Program.volumeCap x root z U) +
      (∑ k ∈ allWallKeys (Ret d hn keep htop hsingle).cells (headTests hn C hc hn2 hT root hs),
        wall k * PrimaryFlow.Program.volumeCap x root z k.2) +
      ∑ t, (walls3 t).budget ≤ (Column.J:ℝ) * tab.value z) :
    OnFlows ((C.fullPrescription T).links L hc hK) tab z := by
  refine headsAllRulesFlows hn C L hc hK hn2 hT root hs A cheap hz sps wall wnn W small walls1
    walls2 walls3 ?_ est final
  intro r one hW _
  obtain ⟨Dw,hDw,hlift⟩ := hW
  -- the wall child of the row
  obtain ⟨q,X⟩ := r
  have hv := (all_with hn root (fullLabels d C (T := T)) hs hn2 hT hc q X.val).mp X.property
  obtain ⟨w0,hw0⟩ := wall_lift hv.1.sub one
  have hw0' : outer (Ret d hn keep htop hsingle).cells ⟨q,X⟩ \
      inner (Ret d hn keep htop hsingle).cells ⟨q,X⟩ = Family.lift w0.val.val := hw0
  have hD : w0.val.val = Dw := Family.lift_injective (hw0'.symm.trans hlift)
  -- the parent of a wall is unique
  have parent : ∀ (q' : (Ret d hn keep htop hsingle).Node) (w' : (Ret d hn keep htop hsingle).Child q'),
      w'.val.val = Dw → q = q' := fun q' w' hw' =>
    (Ret d hn keep htop hsingle).parent_unique w0.2
      (by
        have e : w0.val = w'.val := Subtype.ext (hD.trans hw'.symm)
        rw [e]
        exact w'.2)
  rcases cover Dw hDw with ⟨t,ht,hp⟩|⟨t,ht,hp⟩|⟨t,ht⟩
  · have hq := parent (walls1 t).q (walls1 t).w ht
    refine .inl ⟨t,hq,?_,?_⟩
    · rw [hlift,← ht]
      rfl
    · change (walls1 t).price ≤ wall (q,outer (Ret d hn keep htop hsingle).cells ⟨q,X⟩ \
        inner (Ret d hn keep htop hsingle).cells ⟨q,X⟩)
      rw [hlift,hq]
      exact hp
  · have hq := parent (walls2 t).q (walls2 t).w ht
    refine .inr (.inl ⟨t,hq,?_,?_⟩)
    · rw [hlift,← ht]
      rfl
    · change (walls2 t).price ≤ wall (q,outer (Ret d hn keep htop hsingle).cells ⟨q,X⟩ \
        inner (Ret d hn keep htop hsingle).cells ⟨q,X⟩)
      rw [hlift,hq]
      exact hp
  · have hq := parent (walls3 t).q (walls3 t).w ht
    refine .inr (.inr ⟨t,hq,?_⟩)
    rw [hlift,← ht]
    rfl

end Heads

section Process
variable {n : ℕ}

/-- The special walls of the process are eligible: root-free with cut above `2 + η` (no locality
needed). -/
theorem procWalls_eligible {x : Vec n} (root : Fin n) (R₀ : RetRule n) (z : ℝ)
    {D : Finset (Fin n)} (hD : D ∈ procWalls x root R₀ z) :
    root ∉ D ∧ 2 + Retention.eta z < cutSum (splitPoint x root) (Family.lift D) := by
  obtain ⟨hp,hb⟩ := mem_specialCells.mp hD
  rcases (retProc_unfold _ _ D).mp hp with h|h
  · exact absurd h hb
  · exact ⟨h.1,h.2.1⟩

variable {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
variable (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀) (hn2 : 2 ≤ n)
  (hT : IsKruskal (-c) T) (root : Fin n)

/-- **The threshold need with special walls for heads given on every retention**, in units of
`J`: the pool's loss, the restorations, the wall purchases at walls of cut above `2 + η`, and the
rule (iii) budgets. -/
def headNeedOf
    (headsOf : ∀ (K : Finset (Fin n) → Prop) (htop : K univ) (hsingle : ∀ v, K {v}),
      Fin (Fintype.card C.Edge + (zeroEdges c T).card) → Heads (Ret d hn K htop hsingle))
    (hsOf : ∀ K a b, HeadSpec hn C (headsOf K a b))
    (poolsOf : ∀ K a b, PrimaryFlow (offer root (headsOf K a b) (fullLabels d C (T := T))) x c
      ((C.fullPrescription T).links L hc hK).s)
    (wallOf : ∀ (K : Finset (Fin n) → Prop) (htop : K univ) (hsingle : ∀ v, K {v}),
      (Ret d hn K htop hsingle).Node × Finset (Cities n) → ℝ)
    (budgetOf : ∀ K : Finset (Fin n) → Prop, K univ → (∀ v, K {v}) → ℝ)
    (K : Finset (Fin n) → Prop) (a : K univ) (b : ∀ v, K {v}) (z : ℝ) : ℝ :=
  ((Column.J:ℝ) * (poolsOf K a b).loss ((C.fullPrescription T).links L hc hK).ledger.m +
    (∑ U ∈ PrimaryFlow.Program.tails (headDiag hn C hc hn2 hT root (hsOf K a b)),
      tailUnitPos (headDiag hn C hc hn2 hT root (hsOf K a b)) (poolsOf K a b) U *
        PrimaryFlow.Program.volumeCap x root z U) +
    (∑ k ∈ allWallKeys (Ret d hn K a b).cells (headTests hn C hc hn2 hT root (hsOf K a b)),
      bigWall x root z k.2 (wallOf K a b k) * PrimaryFlow.Program.volumeCap x root z k.2) +
    budgetOf K a b) / Column.J

variable {hn C L hc hK hn2 hT root} in
theorem headNeed_anti
    {headsOf : ∀ (K : Finset (Fin n) → Prop) (htop : K univ) (hsingle : ∀ v, K {v}),
      Fin (Fintype.card C.Edge + (zeroEdges c T).card) → Heads (Ret d hn K htop hsingle)}
    {hsOf : ∀ K a b, HeadSpec hn C (headsOf K a b)}
    {poolsOf : ∀ K a b, PrimaryFlow (offer root (headsOf K a b) (fullLabels d C (T := T))) x c
      ((C.fullPrescription T).links L hc hK).s}
    {wallOf : ∀ (K : Finset (Fin n) → Prop) (htop : K univ) (hsingle : ∀ v, K {v}),
      (Ret d hn K htop hsingle).Node × Finset (Cities n) → ℝ}
    (wnn : ∀ K a b k, 0 ≤ wallOf K a b k)
    (budgetOf : ∀ K : Finset (Fin n) → Prop, K univ → (∀ v, K {v}) → ℝ)
    (K : Finset (Fin n) → Prop) (a : K univ) (b : ∀ v, K {v}) {z w : ℝ} (hz : 0 ≤ z)
    (hzw : z ≤ w) (hw : w ≤ 1) :
    headNeedOf hn C L hc hK hn2 hT root headsOf hsOf poolsOf wallOf budgetOf K a b w ≤
      headNeedOf hn C L hc hK hn2 hT root headsOf hsOf poolsOf wallOf budgetOf K a b z := by
  unfold headNeedOf
  refine div_le_div_of_nonneg_right (add_le_add (add_le_add (add_le_add le_rfl ?_) ?_) le_rfl)
    J_pos'.le
  · exact sum_le_sum fun U _ => mul_le_mul_of_nonneg_left (volumeCap_anti x root U hz hzw hw)
      (tailUnitPos_nonneg _ _ U)
  · exact sum_le_sum fun k _ => bigWall_cap_anti x root k.2 (wnn K a b k) hz hzw hw

variable {hn C L hc hK hn2 hT root} in
theorem headNeed_ge
    {headsOf : ∀ (K : Finset (Fin n) → Prop) (htop : K univ) (hsingle : ∀ v, K {v}),
      Fin (Fintype.card C.Edge + (zeroEdges c T).card) → Heads (Ret d hn K htop hsingle)}
    {hsOf : ∀ K a b, HeadSpec hn C (headsOf K a b)}
    {poolsOf : ∀ K a b, PrimaryFlow (offer root (headsOf K a b) (fullLabels d C (T := T))) x c
      ((C.fullPrescription T).links L hc hK).s}
    {wallOf : ∀ (K : Finset (Fin n) → Prop) (htop : K univ) (hsingle : ∀ v, K {v}),
      (Ret d hn K htop hsingle).Node × Finset (Cities n) → ℝ}
    (wnn : ∀ K a b k, 0 ≤ wallOf K a b k)
    {budgetOf : ∀ K : Finset (Fin n) → Prop, K univ → (∀ v, K {v}) → ℝ}
    (bnn : ∀ K a b, 0 ≤ budgetOf K a b)
    (K : Finset (Fin n) → Prop) (a : K univ) (b : ∀ v, K {v}) {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    ((Column.J:ℝ) * (-(∑ dd : Dir (Fin ((C.fullPrescription T).links L hc hK).count),
        ((C.fullPrescription T).links L hc hK).s dd.1)) +
      ∑ U : Finset (Cities n), (Column.J:ℝ) *
        (∑ dd : Dir (Fin ((C.fullPrescription T).links L hc hK).count),
          ((C.fullPrescription T).links L hc hK).s dd.1) *
        min ((cutSum (splitPoint x root) U - 2) / 2) 0) / Column.J ≤
    headNeedOf hn C L hc hK hn2 hT root headsOf hsOf poolsOf wallOf budgetOf K a b z := by
  unfold headNeedOf
  refine div_le_div_of_nonneg_right ?_ J_pos'.le
  have h1 : (Column.J:ℝ) * (-(∑ dd : Dir (Fin ((C.fullPrescription T).links L hc hK).count),
        ((C.fullPrescription T).links L hc hK).s dd.1)) +
      ∑ U : Finset (Cities n), (Column.J:ℝ) *
        (∑ dd : Dir (Fin ((C.fullPrescription T).links L hc hK).count),
          ((C.fullPrescription T).links L hc hK).s dd.1) *
        min ((cutSum (splitPoint x root) U - 2) / 2) 0 ≤
      (Column.J:ℝ) * (poolsOf K a b).loss ((C.fullPrescription T).links L hc hK).ledger.m +
      ∑ U ∈ PrimaryFlow.Program.tails (headDiag hn C hc hn2 hT root (hsOf K a b)),
        tailUnitPos (headDiag hn C hc hn2 hT root (hsOf K a b)) (poolsOf K a b) U *
          PrimaryFlow.Program.volumeCap x root z U :=
    need_ge (headDiag hn C hc hn2 hT root (hsOf K a b)) (poolsOf K a b)
      (fun i => ((C.fullPrescription T).links L hc hK).pos i) (ledger_m_nonneg C L hc hK) root hz hz1
  have h2 : 0 ≤ ∑ k ∈ allWallKeys (Ret d hn K a b).cells
      (headTests hn C hc hn2 hT root (hsOf K a b)),
      bigWall x root z k.2 (wallOf K a b k) * PrimaryFlow.Program.volumeCap x root z k.2 :=
    sum_nonneg fun k _ => bigWall_cap_nonneg x root hz hz1 k.2 (wnn K a b k)
  have h3 := bnn K a b
  linarith

/-- **The table for the need with special walls, for heads on every retention**, on the
retention of the downward process. -/
theorem headNeed_table (R₀ : RetRule n)
    (headsOf : ∀ (K : Finset (Fin n) → Prop) (htop : K univ) (hsingle : ∀ v, K {v}),
      Fin (Fintype.card C.Edge + (zeroEdges c T).card) → Heads (Ret d hn K htop hsingle))
    (hsOf : ∀ K a b, HeadSpec hn C (headsOf K a b))
    (poolsOf : ∀ K a b, PrimaryFlow (offer root (headsOf K a b) (fullLabels d C (T := T))) x c
      ((C.fullPrescription T).links L hc hK).s)
    (wallOf : ∀ (K : Finset (Fin n) → Prop) (htop : K univ) (hsingle : ∀ v, K {v}),
      (Ret d hn K htop hsingle).Node × Finset (Cities n) → ℝ)
    (wnn : ∀ K a b k, 0 ≤ wallOf K a b k)
    (budgetOf : ∀ K : Finset (Fin n) → Prop, K univ → (∀ v, K {v}) → ℝ)
    (bnn : ∀ K a b, 0 ≤ budgetOf K a b)
    (g : ℝ → ℝ) (hg : IntervalIntegrable g MeasureTheory.volume 0 1)
    (hfg : ∀ z ∈ Set.Ioo (0:ℝ) 1, headNeedOf hn C L hc hK hn2 hT root headsOf hsOf poolsOf wallOf
      budgetOf (procKeep x root R₀ z) (procKeep_top x root R₀ z) (procKeep_single x root R₀ z) z ≤
        g z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ tab : Retention.Table,
      (∀ z ∈ Set.Ioc (0:ℝ) 1, headNeedOf hn C L hc hK hn2 hT root headsOf hsOf poolsOf wallOf
        budgetOf (procKeep x root R₀ z) (procKeep_top x root R₀ z) (procKeep_single x root R₀ z) z ≤
          tab.value z) ∧
      tab.average ≤ (∫ z in (0:ℝ)..1, g z) + ε :=
  fam_table (procKeep x root R₀) (procKeep_top x root R₀) (procKeep_single x root R₀)
    (keepBreaks x root) (fun _ _ hzw hfree => procKeep_const x root R₀ hzw hfree)
    (headNeedOf hn C L hc hK hn2 hT root headsOf hsOf poolsOf wallOf budgetOf)
    (fun K a b _ _ hz hzw hw => headNeed_anti wnn budgetOf K a b hz hzw hw)
    _ (fun _ hz => headNeed_ge wnn bnn _ _ _ hz.1 hz.2) g hg hfg hε

/-- **The payment side's §8 obligation with special walls, for heads on every retention**: an
integrable majorant of the need with integral at most `X`. -/
def HeadNeedBound (R₀ : RetRule n)
    (headsOf : ∀ (K : Finset (Fin n) → Prop) (htop : K univ) (hsingle : ∀ v, K {v}),
      Fin (Fintype.card C.Edge + (zeroEdges c T).card) → Heads (Ret d hn K htop hsingle))
    (hsOf : ∀ K a b, HeadSpec hn C (headsOf K a b))
    (poolsOf : ∀ K a b, PrimaryFlow (offer root (headsOf K a b) (fullLabels d C (T := T))) x c
      ((C.fullPrescription T).links L hc hK).s)
    (wallOf : ∀ (K : Finset (Fin n) → Prop) (htop : K univ) (hsingle : ∀ v, K {v}),
      (Ret d hn K htop hsingle).Node × Finset (Cities n) → ℝ)
    (budgetOf : ∀ K : Finset (Fin n) → Prop, K univ → (∀ v, K {v}) → ℝ) (X : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, IntervalIntegrable g MeasureTheory.volume 0 1 ∧
    (∀ z ∈ Set.Ioo (0:ℝ) 1, headNeedOf hn C L hc hK hn2 hT root headsOf hsOf poolsOf wallOf
      budgetOf (procKeep x root R₀ z) (procKeep_top x root R₀ z) (procKeep_single x root R₀ z) z ≤
        g z) ∧
    (∫ z in (0:ℝ)..1, g z) ≤ X

theorem headNeed_table_of_bound (R₀ : RetRule n)
    (headsOf : ∀ (K : Finset (Fin n) → Prop) (htop : K univ) (hsingle : ∀ v, K {v}),
      Fin (Fintype.card C.Edge + (zeroEdges c T).card) → Heads (Ret d hn K htop hsingle))
    (hsOf : ∀ K a b, HeadSpec hn C (headsOf K a b))
    (poolsOf : ∀ K a b, PrimaryFlow (offer root (headsOf K a b) (fullLabels d C (T := T))) x c
      ((C.fullPrescription T).links L hc hK).s)
    (wallOf : ∀ (K : Finset (Fin n) → Prop) (htop : K univ) (hsingle : ∀ v, K {v}),
      (Ret d hn K htop hsingle).Node × Finset (Cities n) → ℝ)
    (wnn : ∀ K a b k, 0 ≤ wallOf K a b k)
    (budgetOf : ∀ K : Finset (Fin n) → Prop, K univ → (∀ v, K {v}) → ℝ)
    (bnn : ∀ K a b, 0 ≤ budgetOf K a b) {X : ℝ}
    (hX : HeadNeedBound hn C L hc hK hn2 hT root R₀ headsOf hsOf poolsOf wallOf budgetOf X)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ tab : Retention.Table,
      (∀ z ∈ Set.Ioc (0:ℝ) 1, headNeedOf hn C L hc hK hn2 hT root headsOf hsOf poolsOf wallOf
        budgetOf (procKeep x root R₀ z) (procKeep_top x root R₀ z) (procKeep_single x root R₀ z) z ≤
          tab.value z) ∧
      tab.average ≤ X + ε := by
  obtain ⟨g,hg,hfg,hint⟩ := hX
  obtain ⟨tab,hdom,havg⟩ := headNeed_table hn C L hc hK hn2 hT root R₀ headsOf hsOf poolsOf wallOf
    wnn budgetOf bnn g hg hfg hε
  exact ⟨tab,hdom,by linarith⟩

/-- **Purchases with special walls on the retention of the downward process, for heads on every
retention.** At a threshold `z ∈ (0,1)` with a table dominating the need, `OnFlows` holds given,
on the diagram of the process retention, certificates of rules (i), (ii) and (iii), one for every
special wall of the process (`cover`, with the rule (i) and (ii) prices bounded by the wall
prices), the rule (iii) budgets bounded by `budgetOf`, and the signed input. -/
theorem procHeadsFlows (R₀ : RetRule n)
    (headsOf : ∀ (K : Finset (Fin n) → Prop) (htop : K univ) (hsingle : ∀ v, K {v}),
      Fin (Fintype.card C.Edge + (zeroEdges c T).card) → Heads (Ret d hn K htop hsingle))
    (hsOf : ∀ K a b, HeadSpec hn C (headsOf K a b))
    (poolsOf : ∀ K a b, PrimaryFlow (offer root (headsOf K a b) (fullLabels d C (T := T))) x c
      ((C.fullPrescription T).links L hc hK).s)
    (cheapOf : ∀ K a b l, 0 < (poolsOf K a b).weight l →
      Cover.p * twinCost c root s(l.2.1,l.2.2) ≤
        (Column.J:ℝ) * ((C.fullPrescription T).links L hc hK).s l.1.1)
    (wallOf : ∀ (K : Finset (Fin n) → Prop) (htop : K univ) (hsingle : ∀ v, K {v}),
      (Ret d hn K htop hsingle).Node × Finset (Cities n) → ℝ)
    (wnn : ∀ K a b k, 0 ≤ wallOf K a b k)
    (budgetOf : ∀ K : Finset (Fin n) → Prop, K univ → (∀ v, K {v}) → ℝ)
    {tab : Retention.Table} {z : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1)
    (hdom : headNeedOf hn C L hc hK hn2 hT root headsOf hsOf poolsOf wallOf budgetOf
      (procKeep x root R₀ z) (procKeep_top x root R₀ z) (procKeep_single x root R₀ z) z ≤
        tab.value z)
    {Aux : Type} [Fintype Aux]
    (sps : Aux → Special (headDiag hn C hc hn2 hT root (hsOf (procKeep x root R₀ z)
      (procKeep_top x root R₀ z) (procKeep_single x root R₀ z))))
    {m₁ m₂ m₃ : ℕ}
    (walls1 : Fin m₁ → RuleOne (headDiag hn C hc hn2 hT root (hsOf (procKeep x root R₀ z)
      (procKeep_top x root R₀ z) (procKeep_single x root R₀ z)))
      (poolsOf (procKeep x root R₀ z) (procKeep_top x root R₀ z) (procKeep_single x root R₀ z)) sps)
    (walls2 : Fin m₂ → RuleTwo (headDiag hn C hc hn2 hT root (hsOf (procKeep x root R₀ z)
      (procKeep_top x root R₀ z) (procKeep_single x root R₀ z)))
      (headTests hn C hc hn2 hT root (hsOf (procKeep x root R₀ z) (procKeep_top x root R₀ z)
        (procKeep_single x root R₀ z))) sps x c)
    (walls3 : Fin m₃ → RuleThreeWall (headDiag hn C hc hn2 hT root (hsOf (procKeep x root R₀ z)
      (procKeep_top x root R₀ z) (procKeep_single x root R₀ z)))
      (headTests hn C hc hn2 hT root (hsOf (procKeep x root R₀ z) (procKeep_top x root R₀ z)
        (procKeep_single x root R₀ z))) sps x c)
    (cover : ∀ D ∈ procWalls x root R₀ z,
      (∃ t, (walls1 t).w.val.val = D ∧ (walls1 t).price ≤ wallOf (procKeep x root R₀ z)
        (procKeep_top x root R₀ z) (procKeep_single x root R₀ z) ((walls1 t).q,Family.lift D)) ∨
      (∃ t, (walls2 t).w.val.val = D ∧ (walls2 t).price ≤ wallOf (procKeep x root R₀ z)
        (procKeep_top x root R₀ z) (procKeep_single x root R₀ z) ((walls2 t).q,Family.lift D)) ∨
      (∃ t, (walls3 t).w.val.val = D))
    (hbudget : ∑ t, (walls3 t).budget ≤
      budgetOf (procKeep x root R₀ z) (procKeep_top x root R₀ z) (procKeep_single x root R₀ z))
    (est : ((headDiag hn C hc hn2 hT root (hsOf (procKeep x root R₀ z) (procKeep_top x root R₀ z)
      (procKeep_single x root R₀ z))).withAux (offer root (headsOf (procKeep x root R₀ z)
        (procKeep_top x root R₀ z) (procKeep_single x root R₀ z)) (fullLabels d C (T := T)))
      (fun a => (sps a).col c)).ProjAt c) :
    OnFlows ((C.fullPrescription T).links L hc hK) tab z := by
  have hz0 : 0 ≤ z := hz.1.le
  refine headsCoverFlows hn C L hc hK hn2 hT root (hsOf _ _ _) (poolsOf _ _ _) (cheapOf _ _ _) hz sps
    (fun k => bigWall x root z k.2 (wallOf (procKeep x root R₀ z) (procKeep_top x root R₀ z)
      (procKeep_single x root R₀ z) k))
    (fun k => bigWall_nonneg x root z k.2 (wnn _ _ _ k))
    (procWalls x root R₀ z) (fun q w => proc_child_cut hn hx root R₀ hz0 q w)
    walls1 walls2 walls3 ?_ est ?_
  · intro D hD
    have big := (procWalls_eligible root R₀ z hD).2
    rcases cover D hD with ⟨t,ht,hp⟩|⟨t,ht,hp⟩|⟨t,ht⟩
    · exact .inl ⟨t,ht,by rw [bigWall_of_lt x root _ big]; exact hp⟩
    · exact .inr (.inl ⟨t,ht,by rw [bigWall_of_lt x root _ big]; exact hp⟩)
    · exact .inr (.inr ⟨t,ht⟩)
  · have hJ := J_pos'
    have h := mul_le_mul_of_nonneg_left hdom hJ.le
    unfold headNeedOf at h
    rw [mul_div_cancel₀ _ hJ.ne'] at h
    linarith [hbudget]

/-- **The chain heads plug in**: `procHeadsFlows` with the chain heads and the chain pool of the
common portions on every retention. -/
theorem procChainFlows (R₀ : RetRule n)
    (wallOf : ∀ (K : Finset (Fin n) → Prop) (htop : K univ) (hsingle : ∀ v, K {v}),
      (Ret d hn K htop hsingle).Node × Finset (Cities n) → ℝ)
    (wnn : ∀ K a b k, 0 ≤ wallOf K a b k)
    (budgetOf : ∀ K : Finset (Fin n) → Prop, K univ → (∀ v, K {v}) → ℝ)
    {tab : Retention.Table} {z : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1)
    (hdom : headNeedOf hn C L hc hK hn2 hT root
      (fun K a b => chainHeads hn (keep := K) (htop := a) (hsingle := b) C
        (portionAt (T := T) C L hc hK) hT root)
      (fun K a b => chainHeads_spec hn (keep := K) (htop := a) (hsingle := b) C
        (portionAt (T := T) C L hc hK) hT root)
      (fun K a b => chainPoolAt hn (keep := K) (htop := a) (hsingle := b) C L hc hK hT root)
      wallOf budgetOf
      (procKeep x root R₀ z) (procKeep_top x root R₀ z) (procKeep_single x root R₀ z) z ≤
        tab.value z)
    {Aux : Type} [Fintype Aux]
    (sps : Aux → Special (headDiag hn C hc hn2 hT root
      (chainHeads_spec hn (keep := procKeep x root R₀ z) (htop := procKeep_top x root R₀ z)
        (hsingle := procKeep_single x root R₀ z) C (portionAt (T := T) C L hc hK) hT root)))
    {m₁ m₂ m₃ : ℕ}
    (walls1 : Fin m₁ → RuleOne (headDiag hn C hc hn2 hT root
      (chainHeads_spec hn (keep := procKeep x root R₀ z) (htop := procKeep_top x root R₀ z)
        (hsingle := procKeep_single x root R₀ z) C (portionAt (T := T) C L hc hK) hT root))
      (chainPoolAt hn (keep := procKeep x root R₀ z) (htop := procKeep_top x root R₀ z)
        (hsingle := procKeep_single x root R₀ z) C L hc hK hT root) sps)
    (walls2 : Fin m₂ → RuleTwo (headDiag hn C hc hn2 hT root
      (chainHeads_spec hn (keep := procKeep x root R₀ z) (htop := procKeep_top x root R₀ z)
        (hsingle := procKeep_single x root R₀ z) C (portionAt (T := T) C L hc hK) hT root))
      (headTests hn C hc hn2 hT root
        (chainHeads_spec hn (keep := procKeep x root R₀ z) (htop := procKeep_top x root R₀ z)
          (hsingle := procKeep_single x root R₀ z) C (portionAt (T := T) C L hc hK) hT root))
      sps x c)
    (walls3 : Fin m₃ → RuleThreeWall (headDiag hn C hc hn2 hT root
      (chainHeads_spec hn (keep := procKeep x root R₀ z) (htop := procKeep_top x root R₀ z)
        (hsingle := procKeep_single x root R₀ z) C (portionAt (T := T) C L hc hK) hT root))
      (headTests hn C hc hn2 hT root
        (chainHeads_spec hn (keep := procKeep x root R₀ z) (htop := procKeep_top x root R₀ z)
          (hsingle := procKeep_single x root R₀ z) C (portionAt (T := T) C L hc hK) hT root))
      sps x c)
    (cover : ∀ D ∈ procWalls x root R₀ z,
      (∃ t, (walls1 t).w.val.val = D ∧ (walls1 t).price ≤ wallOf (procKeep x root R₀ z)
        (procKeep_top x root R₀ z) (procKeep_single x root R₀ z) ((walls1 t).q,Family.lift D)) ∨
      (∃ t, (walls2 t).w.val.val = D ∧ (walls2 t).price ≤ wallOf (procKeep x root R₀ z)
        (procKeep_top x root R₀ z) (procKeep_single x root R₀ z) ((walls2 t).q,Family.lift D)) ∨
      (∃ t, (walls3 t).w.val.val = D))
    (hbudget : ∑ t, (walls3 t).budget ≤
      budgetOf (procKeep x root R₀ z) (procKeep_top x root R₀ z) (procKeep_single x root R₀ z))
    (est : ((headDiag hn C hc hn2 hT root
      (chainHeads_spec hn (keep := procKeep x root R₀ z) (htop := procKeep_top x root R₀ z)
        (hsingle := procKeep_single x root R₀ z) C (portionAt (T := T) C L hc hK) hT root)).withAux
      (offer root (chainHeads hn (keep := procKeep x root R₀ z) (htop := procKeep_top x root R₀ z)
        (hsingle := procKeep_single x root R₀ z) C (portionAt (T := T) C L hc hK) hT root)
        (fullLabels d C (T := T)))
      (fun a => (sps a).col c)).ProjAt c) :
    OnFlows ((C.fullPrescription T).links L hc hK) tab z :=
  procHeadsFlows hn C L hc hK hn2 hT root R₀
    (fun K a b => chainHeads hn (keep := K) (htop := a) (hsingle := b) C
      (portionAt (T := T) C L hc hK) hT root)
    (fun K a b => chainHeads_spec hn (keep := K) (htop := a) (hsingle := b) C
      (portionAt (T := T) C L hc hK) hT root)
    (fun K a b => chainPoolAt hn (keep := K) (htop := a) (hsingle := b) C L hc hK hT root)
    (fun K a b => chainPool_cheap hn (keep := K) (htop := a) (hsingle := b) C
      (portionAt (T := T) C L hc hK) L hc hK hT root _ _ _ _)
    wallOf wnn budgetOf hz hdom sps walls1 walls2 walls3 cover hbudget est

end Process

end Reservations.Laminar
