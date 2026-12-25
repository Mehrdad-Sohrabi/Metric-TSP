import Reservations.NeedBound

/-!
# The §8 majorant with the draft's tail set and the site pools

`G_η` of Lemma head:cover "uses only discarded root-free original tails with an outgoing pool".
`sigmaPos` is the largest price of a direction with a given tail cell whose link avoids the root
and has a positive portion: a fixed set of directions, independent of the threshold. A direction
with a positive pool at any threshold is among them (`poolFlow_pos'`, `rootFree_pos`), so the
restoration part of the need is dominated by `∑_U sigmaPos(U)·max 0 (volumeCap)`.

The heads of the site pool differ from the paper's heads only in the clearing data, which does
not change the sides (`headsWith_side`), so the site diagram has the same tails.

`restoreBound e` is the restoration average bound: `e/2 - (2-e)₊/1272` for `e ≥ 1/154` (the
draft's line 3664, `Column.tail`), `max 0 (e/2)` otherwise.

Results, with the loss majorant `ℓ` the only remaining input:
* `paperNeedBound_explicit`: `PaperNeedBound … (∫ℓ + ∑_U sigmaPos(U)·restoreBound(e(U)))` from
  `ℓ ≥` the paper pool's loss (`C_r + L`);
* `siteNeedBound_explicit`: `SiteNeedBound` with the same form of `X` from `ℓ ≥` the paper pool's
  loss minus the supplementary credit (`C_r + L - A - I`, via `sitePool_loss`).
-/
noncomputable section
namespace Reservations.Laminar
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open scoped Classical
set_option maxHeartbeats 4000000

/-- A positive pool entry comes from a positive portion of its link. -/
theorem poolFlow_pos' {n : ℕ} {L' : Family n} {count : ℕ} {root : Fin n}
    {heads : Fin count → Heads L'} {por : Fin count → Label n → ℝ} {dd : Dir (Fin count)}
    {h t : Fin (n+1)} (hp : 0 < poolFlow root heads por dd h t) : ∃ e, 0 < por dd.1 e := by
  rcases Fin.eq_castSucc_or_eq_last h with ⟨u,rfl⟩|rfl
  · rcases Fin.eq_castSucc_or_eq_last t with ⟨v,rfl⟩|rfl
    · rw [pool_cs] at hp
      split_ifs at hp
      · exact ⟨_,hp⟩
      · exact absurd hp (lt_irrefl 0)
    · rw [pool_last_right] at hp
      exact absurd hp (lt_irrefl 0)
  · rw [pool_last_left] at hp
    exact absurd hp (lt_irrefl 0)

/-- The restoration average bound of a tail cell of excess `e`. -/
def restoreBound (e : ℝ) : ℝ := if 1 / 154 ≤ e then e / 2 - max 0 (2 - e) / 1272 else max 0 (e / 2)

theorem capPos_integral_restore {n : ℕ} (x : Edge n → ℝ) (r : Fin n) (U : Finset (Cities n)) :
    (∫ z in (0:ℝ)..1, max 0 (PrimaryFlow.Program.volumeCap x r z U)) ≤
      restoreBound (cutSum (splitPoint x r) U - 2) := by
  unfold restoreBound
  split_ifs with h
  · exact capPos_integral_tail x r U h
  · exact capPos_integral_half x r U

/-- **The integral step.** A function dominated on `(0,1)` by an integrable `ℓ` plus nonnegative
multiples of the positive restoration volumes has an integrable majorant with integral at most
`∫ℓ + ∑_U σ(U)·restoreBound(e(U))`. -/
theorem needBound_core {n : ℕ} (x : Edge n → ℝ) (r : Fin n) (f ℓ : ℝ → ℝ)
    (hℓ : IntervalIntegrable ℓ MeasureTheory.volume 0 1) (S : Finset (Finset (Cities n)))
    (σ : Finset (Cities n) → ℝ) (hσ : ∀ U, 0 ≤ σ U)
    (hf : ∀ z ∈ Set.Ioo (0:ℝ) 1,
      f z ≤ ℓ z + ∑ U ∈ S, σ U * max 0 (PrimaryFlow.Program.volumeCap x r z U)) :
    ∃ g : ℝ → ℝ, IntervalIntegrable g MeasureTheory.volume 0 1 ∧
      (∀ z ∈ Set.Ioo (0:ℝ) 1, f z ≤ g z) ∧
      (∫ z in (0:ℝ)..1, g z) ≤
        (∫ z in (0:ℝ)..1, ℓ z) + ∑ U ∈ S, σ U * restoreBound (cutSum (splitPoint x r) U - 2) := by
  have hsumint : ∀ U ∈ S, IntervalIntegrable
      (fun z => σ U * max 0 (PrimaryFlow.Program.volumeCap x r z U)) MeasureTheory.volume 0 1 :=
    fun U _ => (capPos_integrable x r U).const_mul _
  have hsum : IntervalIntegrable (fun z => ∑ U ∈ S,
      σ U * max 0 (PrimaryFlow.Program.volumeCap x r z U)) MeasureTheory.volume 0 1 := by
    have := IntervalIntegrable.sum S hsumint
    convert this using 1
    funext z
    simp [Finset.sum_apply]
  refine ⟨fun z => ℓ z + ∑ U ∈ S, σ U * max 0 (PrimaryFlow.Program.volumeCap x r z U),
    hℓ.add hsum,hf,?_⟩
  have e1 : (∫ z in (0:ℝ)..1, ℓ z + ∑ U ∈ S, σ U * max 0 (PrimaryFlow.Program.volumeCap x r z U)) =
      (∫ z in (0:ℝ)..1, ℓ z) + ∫ z in (0:ℝ)..1, ∑ U ∈ S,
        σ U * max 0 (PrimaryFlow.Program.volumeCap x r z U) :=
    intervalIntegral.integral_add hℓ hsum
  have e2 : (∫ z in (0:ℝ)..1, ∑ U ∈ S, σ U * max 0 (PrimaryFlow.Program.volumeCap x r z U)) =
      ∑ U ∈ S, ∫ z in (0:ℝ)..1, σ U * max 0 (PrimaryFlow.Program.volumeCap x r z U) :=
    intervalIntegral.integral_finsetSum hsumint
  have e3 : (∑ U ∈ S, ∫ z in (0:ℝ)..1, σ U * max 0 (PrimaryFlow.Program.volumeCap x r z U)) =
      ∑ U ∈ S, σ U * ∫ z in (0:ℝ)..1, max 0 (PrimaryFlow.Program.volumeCap x r z U) :=
    sum_congr rfl fun U _ => intervalIntegral.integral_const_mul _ _
  rw [e1,e2,e3]
  refine add_le_add le_rfl (sum_le_sum fun U _ => ?_)
  exact mul_le_mul_of_nonneg_left (capPos_integral_restore x r U) (hσ U)

section Tails
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
variable (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)

/-- The sides of the paper's heads for any portion function are the fixed sides. -/
theorem headsWith_side {keep : Finset (Fin n) → Prop} {htop : keep univ}
    {hsingle : ∀ v, keep {v}} (por : Fin (Fintype.card C.Edge + (zeroEdges c T).card) → Label n → ℝ)
    (hT : IsKruskal (-c) T) (root : Fin n)
    (i : Fin (Fintype.card C.Edge + (zeroEdges c T).card)) (b : Bool) :
    (paperHeadsWith hn (keep := keep) (htop := htop) (hsingle := hsingle) C por hT root i).side b =
      paperSide C i b := by
  induction i using Fin.addCases with
  | left j =>
    rw [paperHeadsWith_paid,paperPaid_side]
    unfold paperSide
    rw [Fin.addCases_left]
  | right k =>
    rw [paperHeadsWith_free]
    unfold paperSide
    rw [Fin.addCases_right]
    obtain ⟨s0,s1⟩ := freeHeads_spec d hn (keep := keep) (htop := htop) (hsingle := hsingle) hT k
    cases b
    · exact s0
    · exact s1

theorem withDiagram_tail {keep : Finset (Fin n) → Prop} {htop : keep univ}
    {hsingle : ∀ v, keep {v}} (por : Fin (Fintype.card C.Edge + (zeroEdges c T).card) → Label n → ℝ)
    (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (root : Fin n)
    (dd : Dir (Fin (Fintype.card C.Edge + (zeroEdges c T).card))) :
    (diagramWith hn root (fullLabels d C (T := T))
      (paperHeadsWith_spec hn (keep := keep) (htop := htop) (hsingle := hsingle) C por hT root)
      hn2 hT hc).tail dd = paperTail C dd := by
  unfold Diagram.tail paperTail
  rw [← headsWith_side hn C (keep := keep) (htop := htop) (hsingle := hsingle) por hT root]
  ext u
  rw [Set.mem_toFinset]
  exact Iff.rfl

theorem withTails_eq {keep : Finset (Fin n) → Prop} {htop : keep univ}
    {hsingle : ∀ v, keep {v}} (por : Fin (Fintype.card C.Edge + (zeroEdges c T).card) → Label n → ℝ)
    (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (root : Fin n) :
    PrimaryFlow.Program.tails (diagramWith hn root (fullLabels d C (T := T))
      (paperHeadsWith_spec hn (keep := keep) (htop := htop) (hsingle := hsingle) C por hT root)
      hn2 hT hc) = univ.image (paperTail C (T := T)) := by
  unfold PrimaryFlow.Program.tails
  congr 1
  funext dd
  exact withDiagram_tail hn C hc por hn2 hT root dd

/-- **The draft's tail prices.** The largest price of a direction with tail `U` whose link avoids
the root and has a positive portion (an outgoing pool). -/
def sigmaPos (root : Fin n) (por : Fin (Fintype.card C.Edge + (zeroEdges c T).card) → Label n → ℝ)
    (U : Finset (Cities n)) : ℝ :=
  (univ.filter fun dd : Dir (Fin (Fintype.card C.Edge + (zeroEdges c T).card)) =>
    paperTail C dd = U ∧ root ∉ paperSide C dd.1 false ∧ root ∉ paperSide C dd.1 true ∧
      ∃ e, 0 < por dd.1 e).fold max 0 (fun dd => ((C.fullPrescription T).links L hc hK).s dd.1)

theorem sigmaPos_nonneg (root : Fin n)
    (por : Fin (Fintype.card C.Edge + (zeroEdges c T).card) → Label n → ℝ) (U : Finset (Cities n)) :
    0 ≤ sigmaPos C L hc hK root por U :=
  (Finset.le_fold_max 0).mpr (.inl le_rfl)

theorem sigmaPos_le_sigma (root : Fin n)
    (por : Fin (Fintype.card C.Edge + (zeroEdges c T).card) → Label n → ℝ) (U : Finset (Cities n)) :
    sigmaPos C L hc hK root por U ≤ paperSigma C L hc hK (T := T) U := by
  refine (Finset.fold_max_le _).mpr ⟨paperSigma_nonneg C L hc hK U,fun dd hd => ?_⟩
  obtain ⟨_,htail,_⟩ := Finset.mem_filter.mp hd
  exact (Finset.le_fold_max _).mpr (.inr ⟨dd,Finset.mem_filter.mpr ⟨mem_univ _,htail⟩,le_rfl⟩)

/-- The paper's pool: a direction with a positive pool entry is in the draft's tail set. -/
theorem tailUnitPos_le_sigmaPos {keep : Finset (Fin n) → Prop} {htop : keep univ}
    {hsingle : ∀ v, keep {v}} (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (root : Fin n)
    (U : Finset (Cities n)) :
    tailUnitPos (diagramWith hn root (fullLabels d C (T := T))
      (paperHeads_spec hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT root)
      hn2 hT hc) (paperPool hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT root) U ≤
      (Column.J:ℝ) * sigmaPos C L hc hK root (portionAt (T := T) C L hc hK) U := by
  unfold tailUnitPos
  refine mul_le_mul_of_nonneg_left ?_ J_nonneg
  refine (Finset.fold_max_le _).mpr ⟨sigmaPos_nonneg C L hc hK root _ U,fun dd hd => ?_⟩
  obtain ⟨_,htail,h,t,hpos⟩ := Finset.mem_filter.mp hd
  rw [paperDiagram_tail hn C L hc hK hn2 hT root] at htail
  have hpos' : 0 < poolFlow root
      (paperHeads hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT root)
      (rootFree (paperHeads hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT root)
        root (portionAt (T := T) C L hc hK)) dd h t := hpos
  obtain ⟨e,he⟩ := poolFlow_pos' hpos'
  obtain ⟨hp,h0,h1⟩ := rootFree_pos he
  rw [paperHeads_side hn C L hc hK hT root] at h0 h1
  exact (Finset.le_fold_max _).mpr
    (.inr ⟨dd,Finset.mem_filter.mpr ⟨mem_univ _,htail,h0,h1,e,hp⟩,le_rfl⟩)

/-- The site pool: the same, with the site portions. -/
theorem siteUnitPos_le_sigmaPos {keep : Finset (Fin n) → Prop} {htop : keep univ}
    {hsingle : ∀ v, keep {v}} (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (root : Fin n)
    (U : Finset (Cities n)) :
    tailUnitPos (diagramWith hn root (fullLabels d C (T := T))
      (paperHeadsWith_spec hn (keep := keep) (htop := htop) (hsingle := hsingle) C
        (sitePortion (T := T) C) hT root) hn2 hT hc)
      (sitePool hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT root) U ≤
      (Column.J:ℝ) * sigmaPos C L hc hK root (sitePortion (T := T) C) U := by
  unfold tailUnitPos
  refine mul_le_mul_of_nonneg_left ?_ J_nonneg
  refine (Finset.fold_max_le _).mpr ⟨sigmaPos_nonneg C L hc hK root _ U,fun dd hd => ?_⟩
  obtain ⟨_,htail,h,t,hpos⟩ := Finset.mem_filter.mp hd
  rw [withDiagram_tail hn C hc (sitePortion (T := T) C) hn2 hT root] at htail
  have hpos' : 0 < poolFlow root
      (paperHeadsWith hn (keep := keep) (htop := htop) (hsingle := hsingle) C
        (sitePortion (T := T) C) hT root)
      (rootFree (paperHeadsWith hn (keep := keep) (htop := htop) (hsingle := hsingle) C
        (sitePortion (T := T) C) hT root) root (sitePortion (T := T) C)) dd h t := hpos
  obtain ⟨e,he⟩ := poolFlow_pos' hpos'
  obtain ⟨hp,h0,h1⟩ := rootFree_pos he
  rw [headsWith_side hn C (sitePortion (T := T) C) hT root] at h0 h1
  exact (Finset.le_fold_max _).mpr
    (.inr ⟨dd,Finset.mem_filter.mpr ⟨mem_univ _,htail,h0,h1,e,hp⟩,le_rfl⟩)

/-- Generic step: `need ≤ loss + ∑_U σ(U)·max 0 (volumeCap)` from `tailUnitPos ≤ J σ`. -/
theorem need_le_of_unit {loss : ℝ} {S : Finset (Finset (Cities n))} {τ σ : Finset (Cities n) → ℝ}
    (root : Fin n) (z : ℝ) (hτ0 : ∀ U, 0 ≤ τ U) (hτ : ∀ U, τ U ≤ (Column.J:ℝ) * σ U) :
    ((Column.J:ℝ) * loss + ∑ U ∈ S, τ U * PrimaryFlow.Program.volumeCap x root z U) / (Column.J:ℝ) ≤
      loss + ∑ U ∈ S, σ U * max 0 (PrimaryFlow.Program.volumeCap x root z U) := by
  have hJ := J_pos'
  rw [div_le_iff₀ hJ,add_mul,mul_comm _ (Column.J:ℝ),Finset.sum_mul]
  refine add_le_add le_rfl (sum_le_sum fun U _ => ?_)
  have hm : PrimaryFlow.Program.volumeCap x root z U ≤
      max 0 (PrimaryFlow.Program.volumeCap x root z U) := le_max_right _ _
  have hm0 : 0 ≤ max 0 (PrimaryFlow.Program.volumeCap x root z U) := le_max_left _ _
  calc τ U * PrimaryFlow.Program.volumeCap x root z U
      ≤ τ U * max 0 (PrimaryFlow.Program.volumeCap x root z U) :=
        mul_le_mul_of_nonneg_left hm (hτ0 U)
    _ ≤ ((Column.J:ℝ) * σ U) * max 0 (PrimaryFlow.Program.volumeCap x root z U) :=
        mul_le_mul_of_nonneg_right (hτ U) hm0
    _ = σ U * max 0 (PrimaryFlow.Program.volumeCap x root z U) * (Column.J:ℝ) := by ring

/-- The paper's pool with the draft's tail set. -/
theorem paperNeedOf_le_pos (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (root : Fin n)
    (K : Finset (Fin n) → Prop) (htop : K univ) (hsingle : ∀ v, K {v}) (z : ℝ) :
    paperNeedOf hn C L hc hK hn2 hT root K htop hsingle z ≤
      (paperPool hn (keep := K) (htop := htop) (hsingle := hsingle) C L hc hK hT root).loss
        ((C.fullPrescription T).links L hc hK).ledger.m +
      ∑ U ∈ univ.image (paperTail C (T := T)),
        sigmaPos C L hc hK root (portionAt (T := T) C L hc hK) U *
          max 0 (PrimaryFlow.Program.volumeCap x root z U) := by
  unfold paperNeedOf
  rw [paperTails_eq hn C L hc hK hn2 hT root]
  exact need_le_of_unit root z
    (fun U => tailUnitPos_nonneg _ _ U)
    (fun U => tailUnitPos_le_sigmaPos hn C L hc hK (keep := K) (htop := htop) (hsingle := hsingle)
      hn2 hT root U)

/-- The site pool with the draft's tail set. -/
theorem siteNeedOf_le (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (root : Fin n)
    (K : Finset (Fin n) → Prop) (htop : K univ) (hsingle : ∀ v, K {v}) (z : ℝ) :
    siteNeedOf hn C L hc hK hn2 hT root K htop hsingle z ≤
      (sitePool hn (keep := K) (htop := htop) (hsingle := hsingle) C L hc hK hT root).loss
        ((C.fullPrescription T).links L hc hK).ledger.m +
      ∑ U ∈ univ.image (paperTail C (T := T)),
        sigmaPos C L hc hK root (sitePortion (T := T) C) U *
          max 0 (PrimaryFlow.Program.volumeCap x root z U) := by
  unfold siteNeedOf
  rw [withTails_eq hn C hc (sitePortion (T := T) C) hn2 hT root]
  exact need_le_of_unit root z
    (fun U => tailUnitPos_nonneg _ _ U)
    (fun U => siteUnitPos_le_sigmaPos hn C L hc hK (keep := K) (htop := htop) (hsingle := hsingle)
      hn2 hT root U)

/-- **`PaperNeedBound` with an explicit `X`.** From an integrable majorant `ℓ` of the paper
pool's loss (the draft's `C_r + L`) on `(0,1)`:
`X = ∫ℓ + ∑_U sigmaPos(U)·restoreBound(e(U))` over the fixed tail cells. -/
theorem paperNeedBound_explicit (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (root : Fin n)
    (ℓ : ℝ → ℝ) (hℓ : IntervalIntegrable ℓ MeasureTheory.volume 0 1)
    (hloss : ∀ z ∈ Set.Ioo (0:ℝ) 1,
      (paperPool hn (keep := initKeep x root (Retention.eta z)) (htop := initKeep_top x root _)
        (hsingle := initKeep_single x root _) C L hc hK hT root).loss
        ((C.fullPrescription T).links L hc hK).ledger.m ≤ ℓ z) :
    PaperNeedBound hn C L hc hK hn2 hT root ((∫ z in (0:ℝ)..1, ℓ z) +
      ∑ U ∈ univ.image (paperTail C (T := T)),
        sigmaPos C L hc hK root (portionAt (T := T) C L hc hK) U *
          restoreBound (cutSum (splitPoint x root) U - 2)) :=
  needBound_core x root _ ℓ hℓ _ _ (sigmaPos_nonneg C L hc hK root _)
    fun z hz => (paperNeedOf_le_pos hn C L hc hK hn2 hT root _ _ _ z).trans
      (add_le_add (hloss z hz) le_rfl)

/-- **`SiteNeedBound` with an explicit `X`.** From an integrable majorant `ℓ` of the paper
pool's loss minus the supplementary credit (the draft's `C_r + L - A - I`) on `(0,1)`. -/
theorem siteNeedBound_explicit (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (root : Fin n)
    (ℓ : ℝ → ℝ) (hℓ : IntervalIntegrable ℓ MeasureTheory.volume 0 1)
    (hloss : ∀ z ∈ Set.Ioo (0:ℝ) 1,
      (paperPool hn (keep := initKeep x root (Retention.eta z)) (htop := initKeep_top x root _)
        (hsingle := initKeep_single x root _) C L hc hK hT root).loss
        ((C.fullPrescription T).links L hc hK).ledger.m -
      siteCredit hn (keep := initKeep x root (Retention.eta z)) (htop := initKeep_top x root _)
        (hsingle := initKeep_single x root _) C L hc hK hT root ≤ ℓ z) :
    SiteNeedBound hn C L hc hK hn2 hT root ((∫ z in (0:ℝ)..1, ℓ z) +
      ∑ U ∈ univ.image (paperTail C (T := T)),
        sigmaPos C L hc hK root (sitePortion (T := T) C) U *
          restoreBound (cutSum (splitPoint x root) U - 2)) :=
  needBound_core x root _ ℓ hℓ _ _ (sigmaPos_nonneg C L hc hK root _)
    fun z hz => (siteNeedOf_le hn C L hc hK hn2 hT root _ _ _ z).trans
      (add_le_add ((sitePool_loss hn C L hc hK hT root).trans_le (hloss z hz)) le_rfl)

end Tails

end Reservations.Laminar
