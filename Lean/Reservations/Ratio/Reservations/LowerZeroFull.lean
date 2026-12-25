import Reservations.MeanUpperZero

/-!
# A type-zero lower donor pays through its full regime (`m < l`, unpaired)

The mirror of `FullRegimeCover` for the lower donor. If the lower donor `q.i` has type zero and
its mark `h_a` has a marked top `T = ht M`, its concrete need is one on its full regime
`[h_a] = [h_M] = [h_a + value M b] = 0` (`FullRegimeNeed`). For a type-one owner with `m < l`,
`T ≠ m`, and unpaired (`¬ Paired q`: `h_i + h_a` is no slot), the rows of `J_C` (or `J_B`) and the
two full-regime rows are fresh (`fresh_full_lower`; pairing is exactly what would put `h_i` in the
span of the full-regime rows). The full regime has probability `1/4`, and on it the lower source is
one. Hence `E(S | J_C), E(S | J_B) ≥ 1/4` (`meanBounds_lower_full`): both `MeanBounds` fields for
`α ≤ 64`, `β ≤ 64`, whatever the upper donor.
-/

noncomputable section
namespace Reservations.Selection.System
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}

/-- The rows of the exempt panel and the lower donor's two full-regime rows are fresh when
`m < l`, the lower mark's top `ht M` differs from `m`, and the owner is unpaired. -/
theorem fresh_full_lower (hh : D.Distinct) {j : J} (q : D.SinglePair j) {M : J} (bM : Bool)
    (ta : D.Top (D.ht M) (D.mark q.i)) {m : ℕ} (top : D.Top m (D.mark q.k))
    (hml : m < D.ht q.i) (hne : D.ht M ≠ m) (np : ¬ Paired q) (b : Bool) :
    D.Fresh (Sum.elim ![D.mark q.k, D.value q.k q.c, D.value j b, D.mark q.i, D.value q.i q.b]
      ![D.mark q.i + D.value M bM, D.mark M]) := by
  have e3 : D.ht q.i < D.ht q.k := q.earlier
  have e4 : D.ht q.k < D.ht j := q.below
  have hTl : D.ht M < D.ht q.i := D.lower_top ta (D.mark_lower q.i)
  have ff := full_regime_fresh hh bM ta
  have tj := D.top j b
  have tk := D.top q.k q.c
  have tl := D.top q.i q.b
  have hA0 : ∀ l, D.ht M < l → D.test l (D.mark q.i) = 0 := fun l hl => ta.1 l (by omega)
  have hA1 : ∀ l, D.ht M ≤ l → D.test l (D.mark q.i + D.value M bM) = 0 := by
    intro l hl
    rcases Nat.lt_or_ge (D.ht M) l with h | h
    · rw [map_add, ta.1 l (by omega), (D.top M bM).1 l (by omega), add_zero]
    · have e : l = D.ht M := by omega
      rw [e, map_add, ta.2, (D.top M bM).2]
      decide
  have hA2 : ∀ l, D.ht M ≤ l → D.test l (D.mark M) = 0 := fun l hl => D.mark_lower M l hl
  have hK0 : ∀ l, m < l → D.test l (D.mark q.k) = 0 := fun l hl => top.1 l (by omega)
  have hv : D.value M bM + D.mark M = D.value M (!bM) := by
    rw [← D.partner M bM, ← add_assoc, double_zero, zero_add]
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro u hu
    change (∑ i, u i • Sum.elim ![D.mark q.k, D.value q.k q.c, D.value j b, D.mark q.i,
      D.value q.i q.b] ![D.mark q.i + D.value M bM, D.mark M] i) = 0 at hu
    rw [Fintype.sum_sum_type, Fin.sum_univ_five, Fin.sum_univ_two] at hu
    simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.tail_cons,
      Matrix.head_cons] at hu
    have u2 : u (Sum.inl 2) = 0 := by
      have e := congrArg (D.test (D.ht j)) hu
      simp only [map_add, map_smul, map_zero, smul_eq_mul, hK0 (D.ht j) (by omega),
        hA0 (D.ht j) (by omega), hA1 (D.ht j) (by omega), hA2 (D.ht j) (by omega),
        tk.1 (D.ht j) (by omega), tl.1 (D.ht j) (by omega), tj.2,
        mul_zero, mul_one, zero_add, add_zero] at e
      exact e
    have u1 : u (Sum.inl 1) = 0 := by
      have e := congrArg (D.test (D.ht q.k)) hu
      simp only [map_add, map_smul, map_zero, smul_eq_mul, hK0 (D.ht q.k) (by omega),
        hA0 (D.ht q.k) (by omega), hA1 (D.ht q.k) (by omega), hA2 (D.ht q.k) (by omega), tk.2,
        tl.1 (D.ht q.k) (by omega), u2, zero_mul, mul_zero, mul_one, zero_add, add_zero] at e
      exact e
    have u4 : u (Sum.inl 4) = 0 := by
      have e := congrArg (D.test (D.ht q.i)) hu
      simp only [map_add, map_smul, map_zero, smul_eq_mul, hK0 (D.ht q.i) (by omega),
        hA0 (D.ht q.i) (by omega), hA1 (D.ht q.i) (by omega), hA2 (D.ht q.i) (by omega), tl.2,
        u2, u1, zero_mul, mul_zero, mul_one, zero_add, add_zero] at e
      exact e
    rw [u1, u2, u4] at hu
    simp only [zero_smul, add_zero] at hu
    -- hu : u0 • h_i + u3 • h_a + v0 • (h_a + p_M) + v1 • h_M = 0
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · -- the lower top is below `m`: `h_i` has a private top
      have u0 : u (Sum.inl 0) = 0 := by
        have e := congrArg (D.test m) hu
        simp only [map_add, map_smul, map_zero, smul_eq_mul, top.2, hA0 m hlt, hA1 m hlt.le,
          hA2 m hlt.le, mul_zero, mul_one, add_zero] at e
        exact e
      rw [u0, zero_smul, zero_add] at hu
      have hz : combination ![D.mark q.i, D.mark q.i + D.value M bM, D.mark M]
          ![u (Sum.inl 3), u (Sum.inr 0), u (Sum.inr 1)] = 0 := by
        change (∑ i, ![u (Sum.inl 3), u (Sum.inr 0), u (Sum.inr 1)] i •
          ![D.mark q.i, D.mark q.i + D.value M bM, D.mark M] i) = 0
        rw [Fin.sum_univ_three]
        simpa [add_assoc] using hu
      have hz' := ff.inj (hz.trans (map_zero _).symm)
      funext i
      rcases i with i | i
      · fin_cases i
        · exact u0
        · exact u1
        · exact u2
        · exact congrFun hz' 0
        · exact u4
      · fin_cases i
        · exact congrFun hz' 1
        · exact congrFun hz' 2
    · -- the lower top is above `m`: `h_a` has a private top, and pairing is excluded
      have u3 : u (Sum.inl 3) = 0 := by
        have e := congrArg (D.test (D.ht M)) hu
        simp only [map_add, map_smul, map_zero, smul_eq_mul, hK0 (D.ht M) hgt, ta.2,
          hA1 (D.ht M) le_rfl, hA2 (D.ht M) le_rfl, mul_zero, mul_one, zero_add, add_zero] at e
        exact e
      rw [u3, zero_smul, add_zero] at hu
      have u0 : u (Sum.inl 0) = 0 := by
        rcases binary (u (Sum.inl 0)) with h | h
        · exact h
        · exfalso
          rw [h, one_smul] at hu
          rcases binary (u (Sum.inr 0)) with h0 | h0 <;> rcases binary (u (Sum.inr 1)) with h1 | h1 <;>
            rw [h0, h1] at hu <;> simp only [zero_smul, one_smul, add_zero] at hu
          · exact hh.nz q.k hu
          · have e : D.mark q.k = D.mark M := by
              have := congrArg (· + D.mark M) hu
              simpa [add_assoc, double_zero] using this
            have := hh.inj e
            have h1 := congrArg D.ht this
            omega
          · apply np
            refine ⟨M, bM, ?_⟩
            have := congrArg (· + (D.mark q.i + D.value M bM)) hu
            simp only [zero_add] at this
            rw [add_assoc, double_zero, add_zero] at this
            rw [this]
            abel_nf
            rw [two_zsmul, double_zero, zero_add]
          · apply np
            refine ⟨M, !bM, ?_⟩
            have := congrArg (· + ((D.mark q.i + D.value M bM) + D.mark M)) hu
            simp only [zero_add] at this
            rw [add_assoc, double_zero, add_zero] at this
            rw [this, ← hv]
            abel_nf
            rw [two_zsmul, double_zero, zero_add]
      rw [u0, zero_smul, zero_add] at hu
      have hz : combination ![D.mark q.i, D.mark q.i + D.value M bM, D.mark M]
          ![0, u (Sum.inr 0), u (Sum.inr 1)] = 0 := by
        change (∑ i, ![0, u (Sum.inr 0), u (Sum.inr 1)] i •
          ![D.mark q.i, D.mark q.i + D.value M bM, D.mark M] i) = 0
        rw [Fin.sum_univ_three]
        simpa [add_assoc] using hu
      have hz' := ff.inj (hz.trans (map_zero _).symm)
      funext i
      rcases i with i | i
      · fin_cases i
        · exact u0
        · exact u1
        · exact u2
        · exact u3
        · exact u4
      · fin_cases i
        · exact congrFun hz' 1
        · exact congrFun hz' 2
  · have nj := D.bound j
    rintro (i | i)
    · fin_cases i
      · exact below_of_top_lt top (by omega)
      · exact below_of_top_lt tk (by omega)
      · exact below_of_top_lt tj nj
      · exact below_of_top_lt ta (by omega)
      · exact below_of_top_lt tl (by omega)
    · fin_cases i
      · intro l hl
        exact hA1 l (by omega)
      · intro l hl
        exact hA2 l (by omega)

variable [Fintype J]

/-- The lower source is one on the lower donor's full regime at an active negative lower slot. -/
theorem src_lower_one (reg : D.Regular) (hh : D.Distinct) (Z : D.Family) (w : OwnerPlan Z)
    (hw : NeedsReadable w) (hfr : FullRegimeNeed w) {j : J} (q : D.SinglePair j) {M : J}
    (bM : Bool) (ta : D.Top (D.ht M) (D.mark q.i)) (h0 : number (Z q.i).code = 0)
    {x : Mask A} {s : J → Bool} (act : x (D.mark q.i) = 0) (hn : s q.i ≠ q.b)
    (f1 : x (D.mark q.i + D.value M bM) = 0) (f2 : x (D.mark M) = 0) :
    1 ≤ w.src j q.i q.b x s := by
  have e4 : D.ht q.i < D.ht j := q.earlier.trans q.below
  obtain ⟨no, hp⟩ := code_zero_empty h0
  set C' := decide (x (D.value q.i q.b) = 0)
  have hsrc := src_ge_fee_zero reg hh Z w hw (l := j) (i := q.i) q.b C' e4 h0 act rfl hn
  have lo := w.zeroBudget q.i no hp q.b C'
  have hi : (1/2 : ℝ) ≤ D.stageMean q.i q.b C' false (fun _ _ => 1) := by
    have h8 := (Z q.i).mean_addr reg hh ((if C' then (0:F) else 1), (0:F), (Z q.i).zero != q.b)
    unfold stageMean
    simp only [mul_one]
    rw [show (fun x s => D.stage q.i q.b C' false x s) = (fun x s => if (Z q.i).addr x s =
        ((if C' then (0:F) else 1), (0:F), (Z q.i).zero != q.b) then (1:ℝ) else 0) from
      funext fun x => funext fun s => stage_addr (Z q.i) q.b C' x s, h8]
    norm_num
  have hb := (D.extend_bounds (fun x s => (w.zeroRange q.i x s).2) lo hi x s).1
  have hg : w.zeroNeed q.i x s = 1 := hfr q.i M bM x s h0 ta act f1 f2
  linarith

/-- **Both mean bounds through the lower donor's full regime**: a type-one owner whose lower donor
has type zero with a marked top `ht M ≠ m`, with `m < l` and unpaired, has `E(S | J_C) ≥ 1/4` and
`E(S | J_B) ≥ 1/4`; so both `MeanBounds` fields hold for `α ≤ 64` and `β ≤ 64`. -/
theorem meanBounds_lower_full (reg : D.Regular) (hh : D.Distinct) (Z : D.Family)
    (w : OwnerPlan Z) (hw : NeedsReadable w) (hfr : FullRegimeNeed w) {j : J}
    (q : D.SinglePair j) (hpc : ¬ D.pairedChild j) {M : J}
    (ta : D.Top (D.ht M) (D.mark q.i)) (h0 : number (Z q.i).code = 0) {m : ℕ}
    (top : D.Top m (D.mark q.k)) (hml : m < D.ht q.i) (hne : D.ht M ≠ m) (np : ¬ Paired q)
    (hα : (w.numbers j).α ≤ 64) (hβ : (w.numbers j).β ≤ 64) (b C : Bool) :
    (w.numbers j).takeC ≤
        D.stageMean j b C (!C)
          (panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b)) ∧
      (w.numbers j).takeB ≤
        D.stageMean j b C false
          (panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b)) := by
  have fresh := fresh_full_lower hh q true ta top hml hne np b
  have inj := inj_kji q
  let FR : Draw J A := fun x _ => ind (x (D.mark q.i + D.value M true) = 0 ∧ x (D.mark M) = 0)
  have hFR : D.mean FR = 1/4 :=
    fresh_pair_zero_mean reg.complete (D.fresh_right fresh)
  have FRobs : ∀ x s, FR x s = fullFun (observe ![D.mark q.i + D.value M true, D.mark M] x)
      (s ∘ (Fin.elim0 : Fin 0 → J)) := fun x s => rfl
  have FR_range : ∀ x s, 0 ≤ FR x s ∧ FR x s ≤ 1 := fun x s => ⟨ind_nonneg _, by
    simp only [FR, ind]; split_ifs <;> norm_num⟩
  -- the excess dominates the event times the full regime, on both panels
  have point : ∀ (k : ℕ) (hk : k = 55 ∨ k = 33) x s, (Profile.single q).event k x s * FR x s ≤
      panelExcess (Profile.single q) k (w.src j q.k q.c) (w.src j q.i q.b) x s := by
    intro k hk x s
    unfold panelExcess clipSum
    by_cases he : ((Profile.single q).item x s).key = k
    · have ev : (Profile.single q).event k x s = 1 := ite_eq_left_of_eq_true 1 0 (eq_true he)
      rw [ev, one_mul, one_mul]
      by_cases hf : x (D.mark q.i + D.value M true) = 0 ∧ x (D.mark M) = 0
      · have hfr1 : FR x s = 1 := ite_eq_left_of_eq_true 1 0 (eq_true hf)
        rw [hfr1]
        have act_n : x (D.mark q.i) = 0 ∧ s q.i ≠ q.b := by
          rcases hk with rfl | rfl
          · obtain ⟨h2, _⟩ := (key55_iff q x s).mp he
            obtain ⟨a1, _, a3⟩ := symbol_five.mp h2
            exact ⟨a1, a3⟩
          · obtain ⟨h2, _⟩ := (key33_iff q x s).mp he
            obtain ⟨a1, _, a3⟩ := symbol_three.mp h2
            exact ⟨a1, a3⟩
        have h1 := src_lower_one reg hh Z w hw hfr q true ta h0 act_n.1 act_n.2 hf.1 hf.2
        have r1 := (w.src_range j q.k q.c x s).1
        exact le_min le_rfl (by linarith)
      · have hfr0 : FR x s = 0 := ite_eq_right_of_eq_false 1 0 (eq_false hf)
        rw [hfr0]
        exact le_min zero_le_one (add_nonneg (w.src_range j q.k q.c x s).1
          (w.src_range j q.i q.b x s).1)
    · have ev : (Profile.single q).event k x s = 0 := ite_eq_right_of_eq_false 1 0 (eq_false he)
      rw [ev, zero_mul, zero_mul]
  constructor
  · refine le_trans ?_ (D.stage_mono j b C (!C) (point 55 (Or.inl rfl)))
    have hmean : D.stageMean j b C (!C) (fun x s => (Profile.single q).event 55 x s * FR x s) =
        8 * (D.mean (fun x s => jcFun q b C (observe ![D.mark q.k, D.value q.k q.c, D.value j b,
            D.mark q.i, D.value q.i q.b] x) (s ∘ ![q.k, j, q.i])) * (1/4)) := by
      unfold stageMean
      rw [show (fun x s => D.stage j b C (!C) x s * ((Profile.single q).event 55 x s * FR x s)) =
          (fun x s => jcFun q b C (observe ![D.mark q.k, D.value q.k q.c, D.value j b, D.mark q.i,
              D.value q.i q.b] x) (s ∘ ![q.k, j, q.i]) *
            fullFun (observe ![D.mark q.i + D.value M true, D.mark M] x)
              (s ∘ (Fin.elim0 : Fin 0 → J)))
          from funext fun x => funext fun s => by
            rw [← mul_assoc, stage_e55_jc q (Z q.i) b C x s, FRobs]]
      rw [D.mean_mul_sum reg.complete fresh inj]
      rw [show (D.mean fun x s => fullFun (observe ![D.mark q.i + D.value M true, D.mark M] x)
          (s ∘ (Fin.elim0 : Fin 0 → J))) = D.mean FR from rfl, hFR]
    have hjc : D.mean (fun x s => jcFun q b C (observe ![D.mark q.k, D.value q.k q.c, D.value j b,
        D.mark q.i, D.value q.i q.b] x) (s ∘ ![q.k, j, q.i])) = 1/256 := by
      have freq := (Profile.single q).type1_freq reg hh (code_single q hpc) b C (!C) 55 (by decide)
      unfold stageMean at freq
      rw [show (fun x s => D.stage j b C (!C) x s * (Profile.single q).event 55 x s) =
          (fun x s => jcFun q b C (observe ![D.mark q.k, D.value q.k q.c, D.value j b, D.mark q.i,
            D.value q.i q.b] x) (s ∘ ![q.k, j, q.i]))
          from funext fun x => funext fun s => stage_e55_jc q (Z q.i) b C x s] at freq
      linarith
    rw [hmean, hjc]
    unfold Totals.takeC
    linarith
  · refine le_trans ?_ (D.stage_mono j b C false (point 33 (Or.inr rfl)))
    have hmean : D.stageMean j b C false (fun x s => (Profile.single q).event 33 x s * FR x s) =
        8 * (D.mean (fun x s => jbFun q b C (observe ![D.mark q.k, D.value q.k q.c, D.value j b,
            D.mark q.i, D.value q.i q.b] x) (s ∘ ![q.k, j, q.i])) * (1/4)) := by
      unfold stageMean
      rw [show (fun x s => D.stage j b C false x s * ((Profile.single q).event 33 x s * FR x s)) =
          (fun x s => jbFun q b C (observe ![D.mark q.k, D.value q.k q.c, D.value j b, D.mark q.i,
              D.value q.i q.b] x) (s ∘ ![q.k, j, q.i]) *
            fullFun (observe ![D.mark q.i + D.value M true, D.mark M] x)
              (s ∘ (Fin.elim0 : Fin 0 → J)))
          from funext fun x => funext fun s => by
            rw [← mul_assoc, stage_e33_jb q (Z q.i) b C x s, FRobs]]
      rw [D.mean_mul_sum reg.complete fresh inj]
      rw [show (D.mean fun x s => fullFun (observe ![D.mark q.i + D.value M true, D.mark M] x)
          (s ∘ (Fin.elim0 : Fin 0 → J))) = D.mean FR from rfl, hFR]
    have hjb : D.mean (fun x s => jbFun q b C (observe ![D.mark q.k, D.value q.k q.c, D.value j b,
        D.mark q.i, D.value q.i q.b] x) (s ∘ ![q.k, j, q.i])) = 1/256 := by
      have freq := (Profile.single q).type1_freq reg hh (code_single q hpc) b C false 33 (by decide)
      unfold stageMean at freq
      rw [show (fun x s => D.stage j b C false x s * (Profile.single q).event 33 x s) =
          (fun x s => jbFun q b C (observe ![D.mark q.k, D.value q.k q.c, D.value j b, D.mark q.i,
            D.value q.i q.b] x) (s ∘ ![q.k, j, q.i]))
          from funext fun x => funext fun s => stage_e33_jb q (Z q.i) b C x s] at freq
      linarith
    rw [hmean, hjb]
    unfold Totals.takeB
    linarith

end Reservations.Selection.System
