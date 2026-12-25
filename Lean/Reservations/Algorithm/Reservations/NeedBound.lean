import Reservations.NeedTable
import Reservations.LinkBounds

/-!
# The §8 average on the payment side

Lemma head:cover of the draft bounds the cover price at threshold `η` by a constant plus
`tγ(C_r + L + G_η + Z_η - A - I)`; Proposition head:sum bounds the average over `η` uniform on
`[0,1/154]` of `γ(C_r + L + G_η + Z_η - A - I)`, together with the shared and candidate terms,
by the head allowances. In the Lean ledger this proposition is the `head` field of
`Grid.Bounds`, with `γ·tab.average` in place of the average. Dividing by `γ`,
`Grid.headRoom` is the room that field leaves for `tab.average`, and `HeadOpen` is the field
itself.

`head_of_needBound`: an integrable majorant of the threshold need whose integral is strictly
below `headRoom` gives a table for which both the purchases' scalar inequality (at every
threshold) and the `head` field hold. So the §8 content is exactly `PaperNeedBound … X` (or
`SiteNeedBound`) with `X < headRoom`.

The restoration part `G_η` is settled here: the restoration volume bound `volumeCap` is
continuous in the threshold, its average is at most `e/2`, and for `e ≥ 1/154` at most
`e/2 - (2-e)/1232`, hence at most the draft's `e/2 - (2-e)₊/1272` (line 3664, `Column.tail`).
-/
noncomputable section
namespace Reservations.Grid
open TSPGap Finset Classical RecursiveTSP Column Bands.Schedules
set_option maxHeartbeats 4000000

variable {n : ℕ} {c x : Vec n} {D : Bands c x} {hx : x ∈ subtourLP n}

/-- The `head` field of `Grid.Bounds` (Proposition head:sum) for a table `tab`. -/
def HeadOpen (hc : IsMetric c) (L : D.Schedules hx) (r : Fin n) (a : Prices n)
    (tab : Retention.Table) : Prop :=
  (gamma:ℝ)*(tab.average) + (R:ℝ)*a.shared + (cQ:ℝ)*(L.candidateFee) ≤
    (mu:ℝ)*gamma*(L.exterior) + 2*((cQ:ℝ)+gamma)*chargeTotal hc D.u (roots c r) +
    (extCost:ℝ)*a.qExt + (poleCost:ℝ)*(3/2-tourOpt c+precision) +
    (Ggap:ℝ)*skippedExcess hc x D.u + bill hc D.u L.removals a.headChildren + a.headSites

/-- The room the `head` field leaves for the average of the threshold need, in the units of
`tab.average`: the head allowances minus the shared and candidate terms, divided by `γ`. -/
def headRoom (hc : IsMetric c) (L : D.Schedules hx) (r : Fin n) (a : Prices n) : ℝ :=
  ((mu:ℝ)*gamma*(L.exterior) + 2*((cQ:ℝ)+gamma)*chargeTotal hc D.u (roots c r) +
    (extCost:ℝ)*a.qExt + (poleCost:ℝ)*(3/2-tourOpt c+precision) +
    (Ggap:ℝ)*skippedExcess hc x D.u + bill hc D.u L.removals a.headChildren + a.headSites -
    (R:ℝ)*a.shared - (cQ:ℝ)*(L.candidateFee)) / (gamma:ℝ)

theorem gamma_pos : (0:ℝ) < (gamma:ℝ) := by
  have h : (0:ℚ) < gamma := by norm_num [gamma,J,t,p,mu,rho]
  exact_mod_cast h

theorem headOpen_iff (hc : IsMetric c) (L : D.Schedules hx) (r : Fin n) (a : Prices n)
    (tab : Retention.Table) : HeadOpen hc L r a tab ↔ tab.average ≤ headRoom hc L r a := by
  unfold HeadOpen headRoom
  rw [le_div_iff₀ gamma_pos]
  constructor <;> intro h <;> linarith

end Reservations.Grid

namespace Reservations.Laminar
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open scoped Classical
set_option maxHeartbeats 4000000

section Restore
variable {n : ℕ}

/-- The restoration volume bound is continuous in the threshold on `[0,1]`. -/
theorem volumeCap_continuousOn (x : Edge n → ℝ) (r : Fin n) (U : Finset (Cities n)) :
    ContinuousOn (fun z => PrimaryFlow.Program.volumeCap x r z U) (Set.uIcc (0:ℝ) 1) := by
  have hfun : (fun z => PrimaryFlow.Program.volumeCap x r z U) =
      fun z : ℝ => min ((cutSum (splitPoint x r) U - 2) / 2)
        (max 0 (cutSum (splitPoint x r) U - 2 - z / 154) / (2 - z / 154)) := by
    funext z
    unfold PrimaryFlow.Program.volumeCap
    rw [Retention.threshold]
  rw [hfun]
  set a := cutSum (splitPoint x r) U - 2 with ha
  have hnum : Continuous (fun z : ℝ => max 0 (a - z / 154)) :=
    continuous_const.max (continuous_const.sub (continuous_id.div_const 154))
  have hden : Continuous (fun z : ℝ => 2 - z / 154) :=
    continuous_const.sub (continuous_id.div_const 154)
  refine ContinuousOn.inf continuousOn_const ?_
  refine hnum.continuousOn.div hden.continuousOn ?_
  intro z hz
  rw [Set.uIcc_of_le zero_le_one] at hz
  have h : (0:ℝ) < 2 - z / 154 := by linarith [hz.2]
  exact h.ne'

theorem volumeCap_integrable (x : Edge n → ℝ) (r : Fin n) (U : Finset (Cities n)) :
    IntervalIntegrable (fun z => PrimaryFlow.Program.volumeCap x r z U) MeasureTheory.volume 0 1 :=
  (volumeCap_continuousOn x r U).intervalIntegrable

/-- The average restoration volume is at most `e/2`. -/
theorem volumeCap_integral_half (x : Edge n → ℝ) (r : Fin n) (U : Finset (Cities n)) :
    (∫ z in (0:ℝ)..1, PrimaryFlow.Program.volumeCap x r z U) ≤
      (cutSum (splitPoint x r) U - 2) / 2 := by
  have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
    (volumeCap_integrable x r U) intervalIntegrable_const
    (fun z _ => (min_le_left _ _ : PrimaryFlow.Program.volumeCap x r z U ≤
      (cutSum (splitPoint x r) U - 2) / 2))
  rw [intervalIntegral.integral_const,sub_zero,one_smul] at h
  exact h

/-- Pointwise, `(e-η)/(2-η) ≤ e/2 - (2-e)η/4` for `η ≤ e ≤ 2`. -/
theorem cap_le_affine {e η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ e) (h2 : e ≤ 2) (hη : η < 2) :
    min (e / 2) (max 0 (e - η) / (2 - η)) ≤ e / 2 - (2 - e) * η / 4 := by
  refine (min_le_right _ _).trans ?_
  rw [max_eq_right (by linarith),div_le_iff₀ (by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.mpr h2) (mul_nonneg h0 h0)]

/-- **The draft's restoration average.** For `1/154 ≤ e(U) ≤ 2` the average restoration volume
over `η` uniform on `[0,1/154]` is at most `e/2 - (2-e)/1232`. -/
theorem volumeCap_integral_le (x : Edge n → ℝ) (r : Fin n) (U : Finset (Cities n))
    (h1 : 1 / 154 ≤ cutSum (splitPoint x r) U - 2) (h2 : cutSum (splitPoint x r) U - 2 ≤ 2) :
    (∫ z in (0:ℝ)..1, PrimaryFlow.Program.volumeCap x r z U) ≤
      (cutSum (splitPoint x r) U - 2) / 2 - (2 - (cutSum (splitPoint x r) U - 2)) / 1232 := by
  set e := cutSum (splitPoint x r) U - 2 with he
  have hpt : ∀ z ∈ Set.Icc (0:ℝ) 1, PrimaryFlow.Program.volumeCap x r z U ≤
      e / 2 - ((2 - e) / 616) * z := by
    intro z hz
    unfold PrimaryFlow.Program.volumeCap
    rw [Retention.threshold,← he]
    have h := cap_le_affine (e := e) (η := z / 154) (by linarith [hz.1]) (by linarith [hz.2])
      h2 (by linarith [hz.2])
    have : e / 2 - (2 - e) * (z / 154) / 4 = e / 2 - ((2 - e) / 616) * z := by ring
    linarith
  have hint : IntervalIntegrable (fun z : ℝ => e / 2 - ((2 - e) / 616) * z)
      MeasureTheory.volume 0 1 :=
    (continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
    (volumeCap_integrable x r U) hint hpt
  have hval : (∫ z in (0:ℝ)..1, e / 2 - ((2 - e) / 616) * z) = e / 2 - (2 - e) / 1232 := by
    have hderiv : ∀ z ∈ Set.uIcc (0:ℝ) 1, HasDerivAt
        (fun z : ℝ => e / 2 * z - (2 - e) / 1232 * z ^ 2) (e / 2 - ((2 - e) / 616) * z) z := by
      intro z _
      have d1 := (hasDerivAt_id z).const_mul (e / 2)
      have d2 := (hasDerivAt_pow 2 z).const_mul ((2 - e) / 1232)
      have hfun : (fun z : ℝ => e / 2 * z - (2 - e) / 1232 * z ^ 2) =
          (fun y => e / 2 * id y) - (fun y => (2 - e) / 1232 * y ^ 2) := by
        funext y
        simp [id]
      rw [hfun]
      convert d1.sub d2 using 1
      norm_num
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    ring
  linarith

/-- **The draft's restoration allowance at remaining cells (line 3664, `Column.tail`).** For
`e(U) ≥ 1/154`, in particular for `e(U) > y₀`, the average restoration volume is at most
`e/2 - (2-e)₊/1272`. -/
theorem volumeCap_integral_tail (x : Edge n → ℝ) (r : Fin n) (U : Finset (Cities n))
    (h1 : 1 / 154 ≤ cutSum (splitPoint x r) U - 2) :
    (∫ z in (0:ℝ)..1, PrimaryFlow.Program.volumeCap x r z U) ≤
      (cutSum (splitPoint x r) U - 2) / 2 - max 0 (2 - (cutSum (splitPoint x r) U - 2)) / 1272 := by
  by_cases h2 : cutSum (splitPoint x r) U - 2 ≤ 2
  · have h := volumeCap_integral_le x r U h1 h2
    rw [max_eq_right (by linarith)]
    have : (2 - (cutSum (splitPoint x r) U - 2)) / 1272 ≤
        (2 - (cutSum (splitPoint x r) U - 2)) / 1232 :=
      div_le_div_of_nonneg_left (by linarith) (by norm_num) (by norm_num)
    linarith
  · rw [max_eq_left (by linarith),zero_div,sub_zero]
    exact volumeCap_integral_half x r U

theorem y0_ge : (1:ℝ) / 154 ≤ (Column.y0:ℝ) := by
  have h : ((1 / 154 : ℚ) : ℝ) ≤ (Column.y0:ℝ) := Rat.cast_le.mpr (by norm_num [Column.y0])
  simpa using h

end Restore

section Head
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
variable (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)

/-- **The §8 obligation and the `head` field.** If the threshold need of the paper's pool has an
integrable majorant whose integral is strictly below the room `headRoom` left by the `head`
field, then one table satisfies both the purchases' scalar inequality at every threshold in
`(0,1]` and the `head` field. -/
theorem head_of_needBound (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (root : Fin n) {X : ℝ}
    (hX : PaperNeedBound hn C L hc hK hn2 hT root X) (a : Grid.Prices n)
    (hlt : X < Grid.headRoom hc L root a) :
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
      Grid.HeadOpen hc L root a tab := by
  obtain ⟨tab,hdom,havg⟩ := paperNeed_table_of_bound hn C L hc hK hn2 hT root hX
    (sub_pos.mpr hlt)
  refine ⟨tab,hdom,(Grid.headOpen_iff hc L root a tab).mpr ?_⟩
  linarith

/-- The same with the site pools. -/
theorem siteHead_of_needBound (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (root : Fin n) {X : ℝ}
    (hX : SiteNeedBound hn C L hc hK hn2 hT root X) (a : Grid.Prices n)
    (hlt : X < Grid.headRoom hc L root a) :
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
      Grid.HeadOpen hc L root a tab := by
  obtain ⟨tab,hdom,havg⟩ := siteNeed_table_of_bound hn C L hc hK hn2 hT root hX
    (sub_pos.mpr hlt)
  refine ⟨tab,hdom,(Grid.headOpen_iff hc L root a tab).mpr ?_⟩
  linarith

end Head

section Majorant
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
variable (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)

/-- The sides of the links of the full prescription: the two children of a paid adjacency,
the two cities of a free edge. They do not depend on the threshold. -/
def paperSide (i : Fin (Fintype.card C.Edge + (zeroEdges c T).card)) (b : Bool) : Finset (Fin n) :=
  Fin.addCases (motive := fun _ => Finset (Fin n))
    (fun j => sideOf (C.adj ((Fintype.equivFin C.Edge).symm j).1
      ((Fintype.equivFin C.Edge).symm j).2) b)
    (fun k => if b then {((zeroEdges c T).equivFin.symm k).val.out.2}
      else {((zeroEdges c T).equivFin.symm k).val.out.1}) i

theorem paperHeads_side {keep : Finset (Fin n) → Prop} {htop : keep univ}
    {hsingle : ∀ v, keep {v}} (hT : IsKruskal (-c) T) (root : Fin n)
    (i : Fin (Fintype.card C.Edge + (zeroEdges c T).card)) (b : Bool) :
    (paperHeads hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT root i).side b =
      paperSide C i b := by
  induction i using Fin.addCases with
  | left j =>
    rw [paperHeads_paid,paperPaid_side]
    unfold paperSide
    rw [Fin.addCases_left]
  | right k =>
    rw [paperHeads_free]
    unfold paperSide
    rw [Fin.addCases_right]
    obtain ⟨s0,s1⟩ := freeHeads_spec d hn (keep := keep) (htop := htop) (hsingle := hsingle) hT k
    cases b
    · exact s0
    · exact s1

/-- The tail cell of a direction, independent of the threshold. -/
def paperTail (dd : Dir (Fin (Fintype.card C.Edge + (zeroEdges c T).card))) : Finset (Cities n) :=
  Family.lift (paperSide C dd.1 (!dd.2))

theorem paperDiagram_tail {keep : Finset (Fin n) → Prop} {htop : keep univ}
    {hsingle : ∀ v, keep {v}} (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (root : Fin n)
    (dd : Dir (Fin (Fintype.card C.Edge + (zeroEdges c T).card))) :
    (diagramWith hn root (fullLabels d C (T := T))
      (paperHeads_spec hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT root)
      hn2 hT hc).tail dd = paperTail C dd := by
  unfold Diagram.tail paperTail
  rw [← paperHeads_side hn C L hc hK (keep := keep) (htop := htop) (hsingle := hsingle) hT root]
  ext u
  rw [Set.mem_toFinset]
  exact Iff.rfl

/-- The largest price of a direction with a given tail cell. -/
def paperSigma (U : Finset (Cities n)) : ℝ :=
  (univ.filter fun dd : Dir (Fin (Fintype.card C.Edge + (zeroEdges c T).card)) =>
    paperTail C dd = U).fold max 0 (fun dd => ((C.fullPrescription T).links L hc hK).s dd.1)

theorem paperSigma_nonneg (U : Finset (Cities n)) : 0 ≤ paperSigma C L hc hK (T := T) U :=
  (Finset.le_fold_max 0).mpr (.inl le_rfl)

theorem tailUnitPos_le_sigma {keep : Finset (Fin n) → Prop} {htop : keep univ}
    {hsingle : ∀ v, keep {v}} (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (root : Fin n)
    (A : PrimaryFlow (offer root (paperHeads hn (keep := keep) (htop := htop) (hsingle := hsingle)
      C L hc hK hT root) (fullLabels d C (T := T))) x c ((C.fullPrescription T).links L hc hK).s)
    (U : Finset (Cities n)) :
    tailUnitPos (diagramWith hn root (fullLabels d C (T := T))
      (paperHeads_spec hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT root)
      hn2 hT hc) A U ≤ (Column.J:ℝ) * paperSigma C L hc hK (T := T) U := by
  unfold tailUnitPos
  refine mul_le_mul_of_nonneg_left ?_ J_nonneg
  refine (Finset.fold_max_le _).mpr ⟨paperSigma_nonneg C L hc hK U,fun dd hd => ?_⟩
  obtain ⟨_,htail,_⟩ := Finset.mem_filter.mp hd
  rw [paperDiagram_tail hn C L hc hK hn2 hT root] at htail
  exact (Finset.le_fold_max _).mpr (.inr ⟨dd,Finset.mem_filter.mpr ⟨mem_univ _,htail⟩,le_rfl⟩)

theorem paperTails_eq {keep : Finset (Fin n) → Prop} {htop : keep univ}
    {hsingle : ∀ v, keep {v}} (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (root : Fin n) :
    PrimaryFlow.Program.tails (diagramWith hn root (fullLabels d C (T := T))
      (paperHeads_spec hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT root)
      hn2 hT hc) = univ.image (paperTail C (T := T)) := by
  unfold PrimaryFlow.Program.tails
  congr 1
  funext dd
  exact paperDiagram_tail hn C L hc hK hn2 hT root dd

/-- **The restoration part of the need is dominated by fixed tail prices.** The need of the
paper's pool is at most its loss plus `∑_U σ(U)·max 0 (volumeCap z U)` over the fixed tail
cells, where `σ(U)` is the largest price of a direction with tail `U`. -/
theorem paperNeedOf_le (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (root : Fin n)
    (K : Finset (Fin n) → Prop) (htop : K univ) (hsingle : ∀ v, K {v}) (z : ℝ) :
    paperNeedOf hn C L hc hK hn2 hT root K htop hsingle z ≤
      (paperPool hn (keep := K) (htop := htop) (hsingle := hsingle) C L hc hK hT root).loss
        ((C.fullPrescription T).links L hc hK).ledger.m +
      ∑ U ∈ univ.image (paperTail C (T := T)), paperSigma C L hc hK (T := T) U *
        max 0 (PrimaryFlow.Program.volumeCap x root z U) := by
  have hJ := J_pos'
  unfold paperNeedOf
  rw [div_le_iff₀ hJ,add_mul,mul_comm _ (Column.J:ℝ),Finset.sum_mul,
    paperTails_eq hn C L hc hK hn2 hT root]
  refine add_le_add le_rfl (sum_le_sum fun U _ => ?_)
  have ht0 := tailUnitPos_nonneg (diagramWith hn root (fullLabels d C (T := T))
    (paperHeads_spec hn (keep := K) (htop := htop) (hsingle := hsingle) C L hc hK hT root)
    hn2 hT hc) (paperPool hn (keep := K) (htop := htop) (hsingle := hsingle) C L hc hK hT root) U
  have ht1 := tailUnitPos_le_sigma hn C L hc hK (keep := K) (htop := htop) (hsingle := hsingle)
    hn2 hT root (paperPool hn (keep := K) (htop := htop) (hsingle := hsingle) C L hc hK hT root) U
  have hm : PrimaryFlow.Program.volumeCap x root z U ≤
      max 0 (PrimaryFlow.Program.volumeCap x root z U) := le_max_right _ _
  have hm0 : 0 ≤ max 0 (PrimaryFlow.Program.volumeCap x root z U) := le_max_left _ _
  calc tailUnitPos _ _ U * PrimaryFlow.Program.volumeCap x root z U
      ≤ tailUnitPos _ _ U * max 0 (PrimaryFlow.Program.volumeCap x root z U) :=
        mul_le_mul_of_nonneg_left hm ht0
    _ ≤ ((Column.J:ℝ) * paperSigma C L hc hK (T := T) U) *
          max 0 (PrimaryFlow.Program.volumeCap x root z U) :=
        mul_le_mul_of_nonneg_right ht1 hm0
    _ = paperSigma C L hc hK (T := T) U * max 0 (PrimaryFlow.Program.volumeCap x root z U) *
          (Column.J:ℝ) := by ring

theorem capPos_integrable (x : Edge n → ℝ) (r : Fin n) (U : Finset (Cities n)) :
    IntervalIntegrable (fun z => max 0 (PrimaryFlow.Program.volumeCap x r z U))
      MeasureTheory.volume 0 1 :=
  (ContinuousOn.sup continuousOn_const (volumeCap_continuousOn x r U)).intervalIntegrable

/-- The positive part of the restoration volume averages at most `max 0 (e/2)`. -/
theorem capPos_integral_half (x : Edge n → ℝ) (r : Fin n) (U : Finset (Cities n)) :
    (∫ z in (0:ℝ)..1, max 0 (PrimaryFlow.Program.volumeCap x r z U)) ≤
      max 0 ((cutSum (splitPoint x r) U - 2) / 2) := by
  have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) zero_le_one
    (capPos_integrable x r U) intervalIntegrable_const
    (fun z _ => (max_le_max le_rfl (min_le_left _ _) :
      max 0 (PrimaryFlow.Program.volumeCap x r z U) ≤
        max 0 ((cutSum (splitPoint x r) U - 2) / 2)))
  rw [intervalIntegral.integral_const,sub_zero,one_smul] at h
  exact h

/-- For `e(U) ≥ 1/154` the positive part of the restoration volume averages at most the draft's
`e/2 - (2-e)₊/1272`. -/
theorem capPos_integral_tail (x : Edge n → ℝ) (r : Fin n) (U : Finset (Cities n))
    (h1 : 1 / 154 ≤ cutSum (splitPoint x r) U - 2) :
    (∫ z in (0:ℝ)..1, max 0 (PrimaryFlow.Program.volumeCap x r z U)) ≤
      (cutSum (splitPoint x r) U - 2) / 2 - max 0 (2 - (cutSum (splitPoint x r) U - 2)) / 1272 := by
  have heq : (fun z => max 0 (PrimaryFlow.Program.volumeCap x r z U)) =ᵐ[MeasureTheory.volume.restrict
      (Set.uIoc (0:ℝ) 1)] fun z => PrimaryFlow.Program.volumeCap x r z U := by
    refine (MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mpr (Filter.Eventually.of_forall ?_)
    intro z hz
    rw [Set.uIoc_of_le zero_le_one] at hz
    refine max_eq_right ?_
    unfold PrimaryFlow.Program.volumeCap
    refine le_min (by linarith) (div_nonneg (le_max_left _ _) ?_)
    rw [Retention.threshold]
    linarith [hz.2]
  rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun z hz =>
    (show max 0 (PrimaryFlow.Program.volumeCap x r z U) = PrimaryFlow.Program.volumeCap x r z U from by
      rw [Set.uIoc_of_le zero_le_one] at hz
      refine max_eq_right ?_
      unfold PrimaryFlow.Program.volumeCap
      refine le_min (by linarith) (div_nonneg (le_max_left _ _) ?_)
      rw [Retention.threshold]
      linarith [hz.2]))]
  exact volumeCap_integral_tail x r U h1

/-- **What remains of `PaperNeedBound`: the loss.** An integrable majorant `ℓ` of the loss of
the paper's pool on `(0,1)` gives `PaperNeedBound` with `X = ∫ℓ + ∑_U σ(U)·∫₀¹ max 0 (volumeCap)`;
the restoration averages are bounded by `capPos_integral_half` and `capPos_integral_tail`. -/
theorem paperNeedBound_of_loss (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (root : Fin n)
    (ℓ : ℝ → ℝ) (hℓ : IntervalIntegrable ℓ MeasureTheory.volume 0 1)
    (hloss : ∀ z ∈ Set.Ioo (0:ℝ) 1,
      (paperPool hn (keep := initKeep x root (Retention.eta z)) (htop := initKeep_top x root _)
        (hsingle := initKeep_single x root _) C L hc hK hT root).loss
        ((C.fullPrescription T).links L hc hK).ledger.m ≤ ℓ z) :
    PaperNeedBound hn C L hc hK hn2 hT root ((∫ z in (0:ℝ)..1, ℓ z) +
      ∑ U ∈ univ.image (paperTail C (T := T)), paperSigma C L hc hK (T := T) U *
        ∫ z in (0:ℝ)..1, max 0 (PrimaryFlow.Program.volumeCap x root z U)) := by
  have hsumint : ∀ U ∈ univ.image (paperTail C (T := T)), IntervalIntegrable
      (fun z => paperSigma C L hc hK (T := T) U * max 0 (PrimaryFlow.Program.volumeCap x root z U))
      MeasureTheory.volume 0 1 :=
    fun U _ => (capPos_integrable x root U).const_mul _
  have hsum : IntervalIntegrable (fun z => ∑ U ∈ univ.image (paperTail C (T := T)),
      paperSigma C L hc hK (T := T) U * max 0 (PrimaryFlow.Program.volumeCap x root z U))
      MeasureTheory.volume 0 1 := by
    have := IntervalIntegrable.sum (univ.image (paperTail C (T := T))) hsumint
    convert this using 1
    funext z
    simp [Finset.sum_apply]
  refine ⟨fun z => ℓ z + ∑ U ∈ univ.image (paperTail C (T := T)), paperSigma C L hc hK (T := T) U *
      max 0 (PrimaryFlow.Program.volumeCap x root z U),
    hℓ.add hsum,fun z hz => ?_,?_⟩
  · exact (paperNeedOf_le hn C L hc hK hn2 hT root _ _ _ z).trans
      (add_le_add (hloss z hz) le_rfl)
  · have e1 : (∫ z in (0:ℝ)..1, ℓ z + ∑ U ∈ univ.image (paperTail C (T := T)),
        paperSigma C L hc hK (T := T) U * max 0 (PrimaryFlow.Program.volumeCap x root z U)) =
        (∫ z in (0:ℝ)..1, ℓ z) + ∫ z in (0:ℝ)..1, ∑ U ∈ univ.image (paperTail C (T := T)),
          paperSigma C L hc hK (T := T) U * max 0 (PrimaryFlow.Program.volumeCap x root z U) :=
      intervalIntegral.integral_add hℓ hsum
    have e2 : (∫ z in (0:ℝ)..1, ∑ U ∈ univ.image (paperTail C (T := T)),
        paperSigma C L hc hK (T := T) U * max 0 (PrimaryFlow.Program.volumeCap x root z U)) =
        ∑ U ∈ univ.image (paperTail C (T := T)), ∫ z in (0:ℝ)..1,
          paperSigma C L hc hK (T := T) U * max 0 (PrimaryFlow.Program.volumeCap x root z U) :=
      intervalIntegral.integral_finsetSum hsumint
    have e3 : (∑ U ∈ univ.image (paperTail C (T := T)), ∫ z in (0:ℝ)..1,
        paperSigma C L hc hK (T := T) U * max 0 (PrimaryFlow.Program.volumeCap x root z U)) =
        ∑ U ∈ univ.image (paperTail C (T := T)), paperSigma C L hc hK (T := T) U *
          ∫ z in (0:ℝ)..1, max 0 (PrimaryFlow.Program.volumeCap x root z U) :=
      sum_congr rfl fun U _ => intervalIntegral.integral_const_mul _ _
    exact le_of_eq (e1.trans (by rw [e2,e3]))

end Majorant

end Reservations.Laminar
