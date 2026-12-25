import Reservations.TableFit
import Reservations.SitePools

/-!
# A retention table for the threshold need

On the paper's initial retention at `η = eta z = z/154` the threshold need is
`J·loss + ∑_U tailUnitPos(U)·volumeCap(z,U)`, the scalar inequality of `paperFlows` and
`siteFlows`. A cell `D` is retained from `z = 154(cut(D) - 2)` on, so the retained family is
constant between these finitely many breakpoints (`initKeep_const`). With the family fixed only
the restoration volumes `volumeCap` move, and they are antitone in `z` (`volumeCap_anti`). So the
need is antitone between breakpoints and bounded below, and `Table.exists_fit_le` gives, for
every `ε > 0` and every integrable majorant `g` of the need, a table that dominates the need
on `(0,1]` with `tab.average ≤ ∫₀¹ g + ε` (`paperNeed_table`, `siteNeed_table`). The purchases'
scalar inequality is then proved for that table, and the §8 numbers move to the payment side
through `γ·tab.average`.
-/
noncomputable section
namespace Reservations.Laminar
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open scoped Classical
set_option maxHeartbeats 4000000

section Generic
variable {n : ℕ}

/-- The restoration volume bound is antitone in the threshold. -/
theorem volumeCap_anti (x : Edge n → ℝ) (r : Fin n) (U : Finset (Cities n)) {z w : ℝ}
    (hz : 0 ≤ z) (hzw : z ≤ w) (hw : w ≤ 1) :
    PrimaryFlow.Program.volumeCap x r w U ≤ PrimaryFlow.Program.volumeCap x r z U := by
  unfold PrimaryFlow.Program.volumeCap
  rw [Retention.threshold,Retention.threshold]
  set a := cutSum (splitPoint x r) U - 2 with ha
  have e1 : cutSum (splitPoint x r) U - 2 - z / 154 = a - z / 154 := by rw [ha]
  have e2 : cutSum (splitPoint x r) U - 2 - w / 154 = a - w / 154 := by rw [ha]
  rw [e1,e2]
  set η₁ := z / 154 with h1
  set η₂ := w / 154 with h2
  have h01 : 0 ≤ η₁ := by rw [h1]; positivity
  have h12 : η₁ ≤ η₂ := by rw [h1,h2]; linarith
  have h2lt : η₂ < 2 := by rw [h2]; linarith
  have p1 : 0 < 2 - η₁ := by linarith
  have p2 : 0 < 2 - η₂ := by linarith
  refine le_min (min_le_left _ _) ?_
  by_cases hA : 2 ≤ a
  · refine (min_le_left _ _).trans ?_
    rw [max_eq_right (by linarith)]
    rw [div_le_div_iff₀ (by norm_num) p1]
    nlinarith
  · push Not at hA
    refine (min_le_right _ _).trans ?_
    by_cases hB : a ≤ η₂
    · rw [max_eq_left (by linarith)]
      rw [zero_div]
      exact div_nonneg (le_max_left _ _) p1.le
    · push Not at hB
      rw [max_eq_right (by linarith),max_eq_right (by linarith)]
      rw [div_le_div_iff₀ p2 p1]
      nlinarith

/-- The breakpoints of the initial retention: a root-free cell `D` is retained from
`z = 154(cut(D) - 2)` on. -/
def keepBreaks (x : Vec n) (root : Fin n) : Finset ℝ :=
  (univ : Finset (Finset (Fin n))).image fun D =>
    154 * (cutSum (splitPoint x root) (Family.lift D) - 2)

/-- Between breakpoints the initial retention does not change. -/
theorem initKeep_const (x : Vec n) (root : Fin n) {z w : ℝ} (hzw : z ≤ w)
    (hfree : ∀ b ∈ keepBreaks x root, ¬ (z < b ∧ b ≤ w)) :
    initKeep x root (Retention.eta z) = initKeep x root (Retention.eta w) := by
  funext D
  apply propext
  unfold initKeep
  rw [Retention.threshold,Retention.threshold]
  constructor
  · rintro (h|h|⟨hr,hc⟩)
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨hr,by linarith⟩)
  · rintro (h|h|⟨hr,hc⟩)
    · exact .inl h
    · exact .inr (.inl h)
    · refine .inr (.inr ⟨hr,?_⟩)
      by_contra hlt
      push Not at hlt
      apply hfree (154 * (cutSum (splitPoint x root) (Family.lift D) - 2))
        (mem_image_of_mem _ (mem_univ D))
      constructor <;> linarith

theorem needOf_congr (needOf : ∀ K : Finset (Fin n) → Prop, K univ → (∀ v, K {v}) → ℝ → ℝ)
    {K₁ K₂ : Finset (Fin n) → Prop} (h : K₁ = K₂) (a₁ : K₁ univ) (b₁ : ∀ v, K₁ {v})
    (a₂ : K₂ univ) (b₂ : ∀ v, K₂ {v}) (z : ℝ) : needOf K₁ a₁ b₁ z = needOf K₂ a₂ b₂ z := by
  subst h
  rfl

/-- **A table for any need that depends on the threshold through the retained family and
antitonically otherwise.** -/
theorem keep_table (x : Vec n) (root : Fin n)
    (needOf : ∀ K : Finset (Fin n) → Prop, K univ → (∀ v, K {v}) → ℝ → ℝ)
    (anti : ∀ K a b z w, 0 ≤ z → z ≤ w → w ≤ 1 → needOf K a b w ≤ needOf K a b z)
    (lo : ℝ) (hlo : ∀ z ∈ Set.Icc (0:ℝ) 1, lo ≤ needOf (initKeep x root (Retention.eta z))
      (initKeep_top x root _) (initKeep_single x root _) z)
    (g : ℝ → ℝ) (hg : IntervalIntegrable g MeasureTheory.volume 0 1)
    (hfg : ∀ z ∈ Set.Ioo (0:ℝ) 1, needOf (initKeep x root (Retention.eta z))
      (initKeep_top x root _) (initKeep_single x root _) z ≤ g z) {ε : ℝ} (hε : 0 < ε) :
    ∃ tab : Retention.Table, (∀ z ∈ Set.Ioc (0:ℝ) 1, needOf (initKeep x root (Retention.eta z))
      (initKeep_top x root _) (initKeep_single x root _) z ≤ tab.value z) ∧
      tab.average ≤ (∫ z in (0:ℝ)..1, g z) + ε := by
  refine Retention.Table.exists_fit_le (fun z => needOf (initKeep x root (Retention.eta z))
    (initKeep_top x root _) (initKeep_single x root _) z) (keepBreaks x root) lo hlo ?_ g hg hfg hε
  intro z w hz hzw hw hfree
  have hK := initKeep_const x root hzw hfree
  have hc := needOf_congr needOf hK.symm (initKeep_top x root _) (initKeep_single x root _)
    (initKeep_top x root _) (initKeep_single x root _) w
  rw [hc]
  exact anti _ _ _ z w hz hzw hw

end Generic

section Bounds
variable {n : ℕ} {I P C : Type} [PartialOrder P] {V : P → Type}
   {F : Offer n I P C} {H : Hierarchy.Cells (Cities n) V} [Fintype I]
   {x c : Edge n → ℝ} {s : I → ℝ}

/-- A tail price is at most `J` times the sum of all direction prices. -/
theorem tailUnitPos_le (D : Diagram F H) (A : PrimaryFlow F x c s) (spos : ∀ i, 0 ≤ s i)
    (U : Finset (Cities n)) :
    tailUnitPos D A U ≤ (Column.J:ℝ) * ∑ d : Dir I, s d.1 := by
  unfold tailUnitPos
  refine mul_le_mul_of_nonneg_left ?_ J_nonneg
  refine (Finset.fold_max_le _).mpr ⟨sum_nonneg fun d _ => spos d.1,fun d _ => ?_⟩
  exact single_le_sum (f := fun d : Dir I => s d.1) (fun d _ => spos d.1) (mem_univ d)

/-- The loss against nonnegative masses is at least minus the sum of all direction prices. -/
theorem loss_ge (A : PrimaryFlow F x c s) (spos : ∀ i, 0 ≤ s i) {m : I → ℝ} (mnn : ∀ i, 0 ≤ m i) :
    -(∑ d : Dir I, s d.1) ≤ A.loss m := by
  unfold PrimaryFlow.loss
  rw [← sum_neg_distrib]
  refine sum_le_sum fun d _ => ?_
  have := A.vol d
  nlinarith [spos d.1,mnn d.1]

/-- The restoration volume bound is at least `min((cut(U) - 2)/2, 0)` below the threshold one. -/
theorem volumeCap_ge (x : Edge n → ℝ) (r : Fin n) (U : Finset (Cities n)) {z : ℝ}
    (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    min ((cutSum (splitPoint x r) U - 2) / 2) 0 ≤ PrimaryFlow.Program.volumeCap x r z U := by
  unfold PrimaryFlow.Program.volumeCap
  refine min_le_min le_rfl ?_
  rw [Retention.threshold]
  exact div_nonneg (le_max_left _ _) (by linarith)

/-- The need is bounded below uniformly in the threshold. -/
theorem need_ge (D : Diagram F H) (A : PrimaryFlow F x c s) (spos : ∀ i, 0 ≤ s i)
    {m : I → ℝ} (mnn : ∀ i, 0 ≤ m i) (r : Fin n) {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    (Column.J:ℝ) * (-(∑ d : Dir I, s d.1)) +
      ∑ U : Finset (Cities n), (Column.J:ℝ) * (∑ d : Dir I, s d.1) *
        min ((cutSum (splitPoint x r) U - 2) / 2) 0 ≤
    (Column.J:ℝ) * A.loss m +
      ∑ U ∈ PrimaryFlow.Program.tails D, tailUnitPos D A U * PrimaryFlow.Program.volumeCap x r z U := by
  have hJ : (0:ℝ) ≤ Column.J := J_nonneg
  have hS : 0 ≤ ∑ d : Dir I, s d.1 := sum_nonneg fun d _ => spos d.1
  refine add_le_add (mul_le_mul_of_nonneg_left (loss_ge A spos mnn) hJ) ?_
  have hneg : ∀ U : Finset (Cities n), (Column.J:ℝ) * (∑ d : Dir I, s d.1) *
      min ((cutSum (splitPoint x r) U - 2) / 2) 0 ≤ 0 :=
    fun U => mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hJ hS) (min_le_right _ _)
  calc ∑ U : Finset (Cities n), (Column.J:ℝ) * (∑ d : Dir I, s d.1) *
        min ((cutSum (splitPoint x r) U - 2) / 2) 0
      ≤ ∑ U ∈ PrimaryFlow.Program.tails D, (Column.J:ℝ) * (∑ d : Dir I, s d.1) *
        min ((cutSum (splitPoint x r) U - 2) / 2) 0 := by
        rw [← sum_compl_add_sum (PrimaryFlow.Program.tails D)]
        have : ∑ U ∈ (PrimaryFlow.Program.tails D)ᶜ, (Column.J:ℝ) * (∑ d : Dir I, s d.1) *
            min ((cutSum (splitPoint x r) U - 2) / 2) 0 ≤ 0 := sum_nonpos fun U _ => hneg U
        linarith
    _ ≤ ∑ U ∈ PrimaryFlow.Program.tails D, tailUnitPos D A U *
        PrimaryFlow.Program.volumeCap x r z U := by
        refine sum_le_sum fun U _ => ?_
        have ht0 := tailUnitPos_nonneg D A U
        have ht1 := tailUnitPos_le D A spos U
        have hc0 := volumeCap_ge x r U hz hz1
        have hm : min ((cutSum (splitPoint x r) U - 2) / 2) 0 ≤ 0 := min_le_right _ _
        nlinarith

end Bounds

section Instances
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
variable (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)

/-- The need of the paper's pool on a retained family `K` at threshold `z`, in units of `J`. -/
def paperNeedOf (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (root : Fin n)
    (K : Finset (Fin n) → Prop) (htop : K univ) (hsingle : ∀ v, K {v}) (z : ℝ) : ℝ :=
  ((Column.J:ℝ) * (paperPool hn (keep := K) (htop := htop) (hsingle := hsingle) C L hc hK hT
      root).loss ((C.fullPrescription T).links L hc hK).ledger.m +
    ∑ U ∈ PrimaryFlow.Program.tails (diagramWith hn root (fullLabels d C (T := T))
        (paperHeads_spec hn (keep := K) (htop := htop) (hsingle := hsingle) C L hc hK hT root)
        hn2 hT hc),
      tailUnitPos (diagramWith hn root (fullLabels d C (T := T))
        (paperHeads_spec hn (keep := K) (htop := htop) (hsingle := hsingle) C L hc hK hT root)
        hn2 hT hc)
        (paperPool hn (keep := K) (htop := htop) (hsingle := hsingle) C L hc hK hT root) U *
        PrimaryFlow.Program.volumeCap x root z U) / (Column.J:ℝ)

/-- The need of the site pool on a retained family `K` at threshold `z`, in units of `J`. -/
def siteNeedOf (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (root : Fin n)
    (K : Finset (Fin n) → Prop) (htop : K univ) (hsingle : ∀ v, K {v}) (z : ℝ) : ℝ :=
  ((Column.J:ℝ) * (sitePool hn (keep := K) (htop := htop) (hsingle := hsingle) C L hc hK hT
      root).loss ((C.fullPrescription T).links L hc hK).ledger.m +
    ∑ U ∈ PrimaryFlow.Program.tails (diagramWith hn root (fullLabels d C (T := T))
        (paperHeadsWith_spec hn (keep := K) (htop := htop) (hsingle := hsingle) C
          (sitePortion (T := T) C) hT root) hn2 hT hc),
      tailUnitPos (diagramWith hn root (fullLabels d C (T := T))
        (paperHeadsWith_spec hn (keep := K) (htop := htop) (hsingle := hsingle) C
          (sitePortion (T := T) C) hT root) hn2 hT hc)
        (sitePool hn (keep := K) (htop := htop) (hsingle := hsingle) C L hc hK hT root) U *
        PrimaryFlow.Program.volumeCap x root z U) / (Column.J:ℝ)

theorem J_pos' : (0:ℝ) < Column.J := by
  have h : (0:ℚ) < Column.J := by norm_num [Column.J,Column.p,Column.mu,Column.rho]
  exact_mod_cast h

theorem ledger_m_nonneg (i : Fin ((C.fullPrescription T).links L hc hK).count) :
    0 ≤ ((C.fullPrescription T).links L hc hK).ledger.m i :=
  sum_nonneg fun e _ => ((C.fullPrescription T).links L hc hK).nn i e

/-- **The table for the paper's pool.** For every integrable majorant `g` of the need and every
`ε > 0` there is a table under which the scalar inequality of `paperFlows` holds at every
threshold in `(0,1]`, with `tab.average ≤ ∫₀¹ g + ε`. -/
theorem paperNeed_table (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (root : Fin n)
    (g : ℝ → ℝ) (hg : IntervalIntegrable g MeasureTheory.volume 0 1)
    (hfg : ∀ z ∈ Set.Ioo (0:ℝ) 1, paperNeedOf hn C L hc hK hn2 hT root
      (initKeep x root (Retention.eta z)) (initKeep_top x root _) (initKeep_single x root _) z ≤ g z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ tab : Retention.Table,
      (∀ z ∈ Set.Ioc (0:ℝ) 1,
        (Column.J:ℝ) * (paperPool hn (keep := initKeep x root (Retention.eta z))
          (htop := initKeep_top x root _) (hsingle := initKeep_single x root _) C L hc hK hT
          root).loss ((C.fullPrescription T).links L hc hK).ledger.m +
        (∑ U ∈ PrimaryFlow.Program.tails (diagramWith hn root (fullLabels d C (T := T))
            (paperHeads_spec hn (keep := initKeep x root (Retention.eta z))
              (htop := initKeep_top x root _) (hsingle := initKeep_single x root _) C L hc hK hT
              root) hn2 hT hc),
          tailUnitPos (diagramWith hn root (fullLabels d C (T := T))
            (paperHeads_spec hn (keep := initKeep x root (Retention.eta z))
              (htop := initKeep_top x root _) (hsingle := initKeep_single x root _) C L hc hK hT
              root) hn2 hT hc)
            (paperPool hn (keep := initKeep x root (Retention.eta z))
              (htop := initKeep_top x root _) (hsingle := initKeep_single x root _) C L hc hK hT
              root) U *
            PrimaryFlow.Program.volumeCap x root z U) ≤ (Column.J:ℝ) * tab.value z) ∧
      tab.average ≤ (∫ z in (0:ℝ)..1, g z) + ε := by
  have hJ := J_pos'
  have spos := fun i => ((C.fullPrescription T).links L hc hK).pos i
  set S := ∑ dd : Dir (Fin ((C.fullPrescription T).links L hc hK).count),
    ((C.fullPrescription T).links L hc hK).s dd.1 with hS
  have hanti : ∀ (K : Finset (Fin n) → Prop) (a : K univ) (b : ∀ v, K {v}) (z w : ℝ), 0 ≤ z →
      z ≤ w → w ≤ 1 → paperNeedOf hn C L hc hK hn2 hT root K a b w ≤
        paperNeedOf hn C L hc hK hn2 hT root K a b z := by
    intro K a b z w hz hzw hw
    unfold paperNeedOf
    refine div_le_div_of_nonneg_right (add_le_add le_rfl (sum_le_sum fun U _ => ?_)) hJ.le
    exact mul_le_mul_of_nonneg_left (volumeCap_anti x root U hz hzw hw)
      (tailUnitPos_nonneg _ _ U)
  have hlo : ∀ z ∈ Set.Icc (0:ℝ) 1,
      (Column.J * (-S) + ∑ U : Finset (Cities n), Column.J * S *
        min ((cutSum (splitPoint x root) U - 2) / 2) 0) / Column.J ≤
      paperNeedOf hn C L hc hK hn2 hT root (initKeep x root (Retention.eta z))
        (initKeep_top x root _) (initKeep_single x root _) z := by
    intro z hz
    unfold paperNeedOf
    exact div_le_div_of_nonneg_right
      (need_ge _ _ spos (ledger_m_nonneg C L hc hK) root hz.1 hz.2) hJ.le
  obtain ⟨tab,hdom,havg⟩ := keep_table x root (paperNeedOf hn C L hc hK hn2 hT root) hanti _ hlo g hg
    hfg hε
  refine ⟨tab,fun z hz => ?_,havg⟩
  have h := hdom z hz
  unfold paperNeedOf at h
  rw [div_le_iff₀ hJ] at h
  linarith

/-- **The table for the site pool**, with the supplementary site pools: as `paperNeed_table`. -/
theorem siteNeed_table (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (root : Fin n)
    (g : ℝ → ℝ) (hg : IntervalIntegrable g MeasureTheory.volume 0 1)
    (hfg : ∀ z ∈ Set.Ioo (0:ℝ) 1, siteNeedOf hn C L hc hK hn2 hT root
      (initKeep x root (Retention.eta z)) (initKeep_top x root _) (initKeep_single x root _) z ≤ g z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ tab : Retention.Table,
      (∀ z ∈ Set.Ioc (0:ℝ) 1,
        (Column.J:ℝ) * (sitePool hn (keep := initKeep x root (Retention.eta z))
          (htop := initKeep_top x root _) (hsingle := initKeep_single x root _) C L hc hK hT
          root).loss ((C.fullPrescription T).links L hc hK).ledger.m +
        (∑ U ∈ PrimaryFlow.Program.tails (diagramWith hn root (fullLabels d C (T := T))
            (paperHeadsWith_spec hn (keep := initKeep x root (Retention.eta z))
              (htop := initKeep_top x root _) (hsingle := initKeep_single x root _) C
              (sitePortion (T := T) C) hT root) hn2 hT hc),
          tailUnitPos (diagramWith hn root (fullLabels d C (T := T))
            (paperHeadsWith_spec hn (keep := initKeep x root (Retention.eta z))
              (htop := initKeep_top x root _) (hsingle := initKeep_single x root _) C
              (sitePortion (T := T) C) hT root) hn2 hT hc)
            (sitePool hn (keep := initKeep x root (Retention.eta z))
              (htop := initKeep_top x root _) (hsingle := initKeep_single x root _) C L hc hK hT
              root) U *
            PrimaryFlow.Program.volumeCap x root z U) ≤ (Column.J:ℝ) * tab.value z) ∧
      tab.average ≤ (∫ z in (0:ℝ)..1, g z) + ε := by
  have hJ := J_pos'
  have spos := fun i => ((C.fullPrescription T).links L hc hK).pos i
  set S := ∑ dd : Dir (Fin ((C.fullPrescription T).links L hc hK).count),
    ((C.fullPrescription T).links L hc hK).s dd.1 with hS
  have hanti : ∀ (K : Finset (Fin n) → Prop) (a : K univ) (b : ∀ v, K {v}) (z w : ℝ), 0 ≤ z →
      z ≤ w → w ≤ 1 → siteNeedOf hn C L hc hK hn2 hT root K a b w ≤
        siteNeedOf hn C L hc hK hn2 hT root K a b z := by
    intro K a b z w hz hzw hw
    unfold siteNeedOf
    refine div_le_div_of_nonneg_right (add_le_add le_rfl (sum_le_sum fun U _ => ?_)) hJ.le
    exact mul_le_mul_of_nonneg_left (volumeCap_anti x root U hz hzw hw)
      (tailUnitPos_nonneg _ _ U)
  have hlo : ∀ z ∈ Set.Icc (0:ℝ) 1,
      (Column.J * (-S) + ∑ U : Finset (Cities n), Column.J * S *
        min ((cutSum (splitPoint x root) U - 2) / 2) 0) / Column.J ≤
      siteNeedOf hn C L hc hK hn2 hT root (initKeep x root (Retention.eta z))
        (initKeep_top x root _) (initKeep_single x root _) z := by
    intro z hz
    unfold siteNeedOf
    exact div_le_div_of_nonneg_right
      (need_ge _ _ spos (ledger_m_nonneg C L hc hK) root hz.1 hz.2) hJ.le
  obtain ⟨tab,hdom,havg⟩ := keep_table x root (siteNeedOf hn C L hc hK hn2 hT root) hanti _ hlo g hg
    hfg hε
  refine ⟨tab,fun z hz => ?_,havg⟩
  have h := hdom z hz
  unfold siteNeedOf at h
  rw [div_le_iff₀ hJ] at h
  linarith

/-- **The payment side's §8 obligation for the paper's pool.** An integrable majorant of the
threshold need (in units of `J`) on `(0,1)` whose integral is at most `X`. With it the
purchases' scalar inequality holds for a table of average at most `X + ε`, for every `ε > 0`
(`paperNeed_table_of_bound`), so the head bill pays at most `γ·(X + ε)`. Since `η = z/154`, the
integral over `z` uniform on `[0,1]` is the paper's average over `η` uniform on `[0,1/154]`; in
the paper `X` bounds the average of `C_r + L + G_η` (with special walls also `Z_η`, and with the
site pools `- A - I`), Lemma head:cover and Proposition head:sum. -/
def PaperNeedBound (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (root : Fin n) (X : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, IntervalIntegrable g MeasureTheory.volume 0 1 ∧
    (∀ z ∈ Set.Ioo (0:ℝ) 1, paperNeedOf hn C L hc hK hn2 hT root
      (initKeep x root (Retention.eta z)) (initKeep_top x root _) (initKeep_single x root _) z ≤ g z) ∧
    (∫ z in (0:ℝ)..1, g z) ≤ X

/-- The same obligation for the site pool. -/
def SiteNeedBound (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (root : Fin n) (X : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, IntervalIntegrable g MeasureTheory.volume 0 1 ∧
    (∀ z ∈ Set.Ioo (0:ℝ) 1, siteNeedOf hn C L hc hK hn2 hT root
      (initKeep x root (Retention.eta z)) (initKeep_top x root _) (initKeep_single x root _) z ≤ g z) ∧
    (∫ z in (0:ℝ)..1, g z) ≤ X

theorem paperNeed_table_of_bound (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (root : Fin n) {X : ℝ}
    (hX : PaperNeedBound hn C L hc hK hn2 hT root X) {ε : ℝ} (hε : 0 < ε) :
    ∃ tab : Retention.Table,
      (∀ z ∈ Set.Ioc (0:ℝ) 1,
        (Column.J:ℝ) * (paperPool hn (keep := initKeep x root (Retention.eta z))
          (htop := initKeep_top x root _) (hsingle := initKeep_single x root _) C L hc hK hT
          root).loss ((C.fullPrescription T).links L hc hK).ledger.m +
        (∑ U ∈ PrimaryFlow.Program.tails (diagramWith hn root (fullLabels d C (T := T))
            (paperHeads_spec hn (keep := initKeep x root (Retention.eta z))
              (htop := initKeep_top x root _) (hsingle := initKeep_single x root _) C L hc hK hT
              root) hn2 hT hc),
          tailUnitPos (diagramWith hn root (fullLabels d C (T := T))
            (paperHeads_spec hn (keep := initKeep x root (Retention.eta z))
              (htop := initKeep_top x root _) (hsingle := initKeep_single x root _) C L hc hK hT
              root) hn2 hT hc)
            (paperPool hn (keep := initKeep x root (Retention.eta z))
              (htop := initKeep_top x root _) (hsingle := initKeep_single x root _) C L hc hK hT
              root) U *
            PrimaryFlow.Program.volumeCap x root z U) ≤ (Column.J:ℝ) * tab.value z) ∧
      tab.average ≤ X + ε := by
  obtain ⟨g,hg,hfg,hint⟩ := hX
  obtain ⟨tab,hdom,havg⟩ := paperNeed_table hn C L hc hK hn2 hT root g hg hfg hε
  exact ⟨tab,hdom,by linarith⟩

theorem siteNeed_table_of_bound (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (root : Fin n) {X : ℝ}
    (hX : SiteNeedBound hn C L hc hK hn2 hT root X) {ε : ℝ} (hε : 0 < ε) :
    ∃ tab : Retention.Table,
      (∀ z ∈ Set.Ioc (0:ℝ) 1,
        (Column.J:ℝ) * (sitePool hn (keep := initKeep x root (Retention.eta z))
          (htop := initKeep_top x root _) (hsingle := initKeep_single x root _) C L hc hK hT
          root).loss ((C.fullPrescription T).links L hc hK).ledger.m +
        (∑ U ∈ PrimaryFlow.Program.tails (diagramWith hn root (fullLabels d C (T := T))
            (paperHeadsWith_spec hn (keep := initKeep x root (Retention.eta z))
              (htop := initKeep_top x root _) (hsingle := initKeep_single x root _) C
              (sitePortion (T := T) C) hT root) hn2 hT hc),
          tailUnitPos (diagramWith hn root (fullLabels d C (T := T))
            (paperHeadsWith_spec hn (keep := initKeep x root (Retention.eta z))
              (htop := initKeep_top x root _) (hsingle := initKeep_single x root _) C
              (sitePortion (T := T) C) hT root) hn2 hT hc)
            (sitePool hn (keep := initKeep x root (Retention.eta z))
              (htop := initKeep_top x root _) (hsingle := initKeep_single x root _) C L hc hK hT
              root) U *
            PrimaryFlow.Program.volumeCap x root z U) ≤ (Column.J:ℝ) * tab.value z) ∧
      tab.average ≤ X + ε := by
  obtain ⟨g,hg,hfg,hint⟩ := hX
  obtain ⟨tab,hdom,havg⟩ := siteNeed_table hn C L hc hK hn2 hT root g hg hfg hε
  exact ⟨tab,hdom,by linarith⟩

end Instances

end Reservations.Laminar
