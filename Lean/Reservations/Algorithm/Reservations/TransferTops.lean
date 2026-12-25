import Reservations.TransferHigh
import Reservations.AssignedSingletons
import Reservations.MeanMid

/-!
# Source estimates for the manuscript's detached transfer plan

The proofs below specialize the panel calculations to the new plan.
In particular there is no assumption about the previous selection rule.
The original module at the start of each section identifies the panel
calculation being specialized.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 3200000
set_option linter.unusedSectionVars false

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A} [Fintype J]
variable {Z : D.Family}

/-! ## MeanUpperZero -/

theorem meanBounds_upper_zero (reg : D.Regular) (hh : D.Distinct) (Z : D.Family)
    (w : OwnerPlan Z) (hw : NeedsReadable w) (hfr : FullRegimeNeed w) (hun : UnmarkedNeed w)
    {j : J} (q : D.SinglePair j) (hpc : ¬ D.pairedChild j) {m : ℕ} (top : D.Top m (D.mark q.k))
    (h0 : number (Z q.k).code = 0) (hml : m < D.ht q.i) {T : ℕ} (ta : D.Top T (D.mark q.i))
    (hT : m < T) (hα : (w.numbers j).α ≤ 64) (hβ : (w.numbers j).β ≤ 64) (b C : Bool) :
    (w.numbers j).takeC ≤
        D.stageMean j b C (!C)
          (panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b)) ∧
      (w.numbers j).takeB ≤
        D.stageMean j b C false
          (panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b)) := by
  by_cases hm : ∃ M : J, D.ht M = m
  · obtain ⟨M, hM⟩ := hm
    subst hM
    exact meanBounds_upper_full reg hh Z w hw hfr q hpc top h0 hml ta hT hα hβ b C
  · push Not at hm
    exact meanBounds_upper_unmarked reg hh Z w hw hun q hpc top hm h0 hml ta hT
      (by linarith) (by linarith) b C


/-! ## LowerZeroFull -/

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


/-! ## LowerUnmarked -/

theorem lower_fee_facts (reg : D.Regular) (hh : D.Distinct) (Z : D.Family) (w : OwnerPlan Z)
    (hun : UnmarkedNeed w) {j : J} (q : D.SinglePair j) {T : ℕ} (ta : D.Top T (D.mark q.i))
    (hum : ∀ M : J, D.ht M ≠ T) (h0 : number (Z q.i).code = 0) (C' : Bool) :
    D.Readable (T + 1) (fun x s => ind (x (D.mark q.i) = 0) *
        D.extendFee q.i q.b C' (w.zeroNeed q.i) (fun _ _ => 1) (1/2) x s) ∧
      8 * D.mean (fun x s => ind (x (D.mark q.i) = 0) *
          D.extendFee q.i q.b C' (w.zeroNeed q.i) (fun _ _ => 1) (1/2) x s) *
        D.mean (fun x s => lowerHigh q C' (observe ![D.value q.i q.b] x) (s ∘ ![q.i])) = 1/2 ∧
      8 * D.mean (fun x (_ : J → Bool) => ind (x (D.mark q.i) = 0)) *
        D.mean (fun x s => lowerHigh q C' (observe ![D.value q.i q.b] x) (s ∘ ![q.i])) = 1 ∧
      (∀ x s, D.extendFee q.i q.b C' (w.zeroNeed q.i) (fun _ _ => 1) (1/2) x s ≤ 1) := by
  have hTl : T < D.ht q.i := D.lower_top ta (D.mark_lower q.i)
  obtain ⟨no, hp⟩ := code_zero_empty h0
  have rN : D.Readable (T + 1) (w.zeroNeed q.i) := hun q.i T h0 ta hum
  have rI : D.Readable (T + 1) (fun x (_ : J → Bool) => ind (x (D.mark q.i) = 0)) :=
    (Readable.mask ta.1).comp (fun v => ind (v = 0))
  have rE := readable_extendFee q.i q.b C' (1/2) rN (Readable.const (n := T + 1) (1:ℝ))
  have rF : D.Readable (T + 1) (fun x s => ind (x (D.mark q.i) = 0) *
      D.extendFee q.i q.b C' (w.zeroNeed q.i) (fun _ _ => 1) (1/2) x s) :=
    Readable.of_eq (rI.comp₂ rE (fun a c => a * c)) (fun _ _ => rfl)
  have hr1 : D.HighRows (T + 1) ![D.value q.i q.b] :=
    highRows1 (D.top q.i q.b) (by omega) (D.bound q.i)
  have inj1 : Function.Injective ![q.i] := fun a c _ => Subsingleton.elim a c
  have hj1 : ∀ u, T + 1 ≤ D.ht (![q.i] u) := by
    intro u
    fin_cases u
    simp only [Matrix.cons_val_fin_one]
    omega
  have lo := w.zeroBudget q.i no hp q.b C'
  have one := stage_one reg hh (Z q.i) q.b C'
  have hi : (1/2 : ℝ) ≤ D.stageMean q.i q.b C' false (fun _ _ => 1) := by rw [one]; norm_num
  have mean := D.extend_mean lo hi
  refine ⟨rF, ?_, ?_, fun x s => (D.extend_bounds (fun x s => (w.zeroRange q.i x s).2) lo hi x s).2⟩
  · unfold stageMean at mean
    rw [show (fun x s => D.stage q.i q.b C' false x s *
        D.extendFee q.i q.b C' (w.zeroNeed q.i) (fun _ _ => 1) (1/2) x s) =
        (fun x s => (ind (x (D.mark q.i) = 0) *
          D.extendFee q.i q.b C' (w.zeroNeed q.i) (fun _ _ => 1) (1/2) x s) *
          lowerHigh q C' (observe ![D.value q.i q.b] x) (s ∘ ![q.i]))
        from funext fun x => funext fun s => by rw [stage_lower_split]; ring] at mean
    rw [D.mean_mul_readable rF hr1 ![q.i] inj1 hj1 (lowerHigh q C')] at mean
    linarith
  · unfold stageMean at one
    simp only [mul_one] at one
    rw [show (fun x s => D.stage q.i q.b C' false x s) =
        (fun x s => ind (x (D.mark q.i) = 0) * lowerHigh q C' (observe ![D.value q.i q.b] x) (s ∘ ![q.i]))
        from funext fun x => funext fun s => stage_lower_split q C' x s] at one
    rw [D.mean_mul_readable rI hr1 ![q.i] inj1 hj1 (lowerHigh q C')] at one
    linarith

theorem meanBounds_lower_unmarked (reg : D.Regular) (hh : D.Distinct) (Z : D.Family)
    (w : OwnerPlan Z) (hw : NeedsReadable w) (hun : UnmarkedNeed w) {j : J}
    (q : D.SinglePair j) (hpc : ¬ D.pairedChild j) {T : ℕ} (ta : D.Top T (D.mark q.i))
    (hum : ∀ M : J, D.ht M ≠ T) (h0 : number (Z q.i).code = 0) {m : ℕ}
    (top : D.Top m (D.mark q.k)) (hTm : T < m) (hml : m < D.ht q.i)
    (hα : (w.numbers j).α ≤ 192) (hβ : (w.numbers j).β ≤ 128) (b C : Bool) :
    (w.numbers j).takeC ≤
        D.stageMean j b C (!C)
          (panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b)) ∧
      (w.numbers j).takeB ≤
        D.stageMean j b C false
          (panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b)) := by
  have e3 : D.ht q.i < D.ht q.k := q.earlier
  have e4 : D.ht q.k < D.ht j := q.below
  have hr4 : D.HighRows (T + 1) ![D.mark q.k, D.value q.i q.b, D.value q.k q.c, D.value j b] :=
    highRows4 top (D.top q.i q.b) (D.top q.k q.c) (D.top j b) hml e3 e4 (D.bound j) (by omega)
  have inj3 := inj_kji3 q
  have hj3 : ∀ u, T + 1 ≤ D.ht (![q.k, j, q.i] u) := by
    intro u
    fin_cases u <;> simp <;> omega
  have rI : D.Readable (T + 1) (fun x (_ : J → Bool) => ind (x (D.mark q.i) = 0)) :=
    (Readable.mask ta.1).comp (fun v => ind (v = 0))
  -- the excess dominates the event times the fee, on both panels
  have point : ∀ (k : ℕ) (C' : Bool), (k = 55 ∧ C' = true) ∨ (k = 33 ∧ C' = false) → ∀ x s,
      (Profile.single q).event k x s *
          D.extendFee q.i q.b C' (w.zeroNeed q.i) (fun _ _ => 1) (1/2) x s ≤
        panelExcess (Profile.single q) k (w.src j q.k q.c) (w.src j q.i q.b) x s := by
    intro k C' hk x s
    unfold panelExcess clipSum
    by_cases he : ((Profile.single q).item x s).key = k
    · have ev : (Profile.single q).event k x s = 1 := ite_eq_left_of_eq_true 1 0 (eq_true he)
      rw [ev, one_mul, one_mul]
      have st : x (D.mark q.i) = 0 ∧ decide (x (D.value q.i q.b) = 0) = C' ∧ s q.i ≠ q.b := by
        rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · obtain ⟨h2, _⟩ := (key55_iff q x s).mp he
          obtain ⟨a1, a2, a3⟩ := symbol_five.mp h2
          exact ⟨a1, by simp [a2], a3⟩
        · obtain ⟨h2, _⟩ := (key33_iff q x s).mp he
          obtain ⟨a1, a2, a3⟩ := symbol_three.mp h2
          exact ⟨a1, by simp [a2], a3⟩
      have hsrc := src_ge_fee_zero reg hh Z w hw (l := j) (i := q.i) q.b C' (e3.trans e4) h0
        st.1 st.2.1 st.2.2
      have hle := (lower_fee_facts reg hh Z w hun q ta hum h0 C').2.2.2 x s
      have r1 := (w.src_range j q.k q.c x s).1
      exact le_min hle (by linarith)
    · have ev : (Profile.single q).event k x s = 0 := ite_eq_right_of_eq_false 1 0 (eq_false he)
      rw [ev, zero_mul, zero_mul]
  constructor
  · obtain ⟨rF, hFH, hIH, -⟩ := lower_fee_facts reg hh Z w hun q ta hum h0 true
    refine le_trans ?_ (D.stage_mono j b C (!C) (point 55 true (Or.inl ⟨rfl, rfl⟩)))
    have hmean : D.stageMean j b C (!C) (fun x s => (Profile.single q).event 55 x s *
        D.extendFee q.i q.b true (w.zeroNeed q.i) (fun _ _ => 1) (1/2) x s) =
        8 * (D.mean (fun x s => ind (x (D.mark q.i) = 0) *
            D.extendFee q.i q.b true (w.zeroNeed q.i) (fun _ _ => 1) (1/2) x s) *
          D.mean (fun x s => jcLow q b C (observe ![D.mark q.k, D.value q.i q.b, D.value q.k q.c,
            D.value j b] x) (s ∘ ![q.k, j, q.i]))) := by
      unfold stageMean
      rw [show (fun x s => D.stage j b C (!C) x s * ((Profile.single q).event 55 x s *
          D.extendFee q.i q.b true (w.zeroNeed q.i) (fun _ _ => 1) (1/2) x s)) =
          (fun x s => (ind (x (D.mark q.i) = 0) *
            D.extendFee q.i q.b true (w.zeroNeed q.i) (fun _ _ => 1) (1/2) x s) *
            jcLow q b C (observe ![D.mark q.k, D.value q.i q.b, D.value q.k q.c, D.value j b] x)
              (s ∘ ![q.k, j, q.i]))
          from funext fun x => funext fun s => by
            rw [← mul_assoc, stage_e55_low q (Z q.i) b C x s]
            ring]
      rw [D.mean_mul_readable rF hr4 ![q.k, j, q.i] inj3 hj3 (jcLow q b C)]
    have hIG : 8 * D.mean (fun x (_ : J → Bool) => ind (x (D.mark q.i) = 0)) *
        D.mean (fun x s => jcLow q b C (observe ![D.mark q.k, D.value q.i q.b, D.value q.k q.c,
          D.value j b] x) (s ∘ ![q.k, j, q.i])) = 1/32 := by
      have freq := (Profile.single q).type1_freq reg hh (code_single q hpc) b C (!C) 55 (by decide)
      unfold stageMean at freq
      rw [show (fun x s => D.stage j b C (!C) x s * (Profile.single q).event 55 x s) =
          (fun x s => ind (x (D.mark q.i) = 0) *
            jcLow q b C (observe ![D.mark q.k, D.value q.i q.b, D.value q.k q.c, D.value j b] x)
              (s ∘ ![q.k, j, q.i]))
          from funext fun x => funext fun s => stage_e55_low q (Z q.i) b C x s] at freq
      rw [D.mean_mul_readable rI hr4 ![q.k, j, q.i] inj3 hj3 (jcLow q b C)] at freq
      linarith
    rw [hmean]
    set Fm := D.mean (fun x s => ind (x (D.mark q.i) = 0) *
        D.extendFee q.i q.b true (w.zeroNeed q.i) (fun _ _ => 1) (1/2) x s)
    set Hm := D.mean (fun x s => lowerHigh q true (observe ![D.value q.i q.b] x) (s ∘ ![q.i]))
    set Im := D.mean (fun x (_ : J → Bool) => ind (x (D.mark q.i) = 0))
    set Gm := D.mean (fun x s => jcLow q b C (observe ![D.mark q.k, D.value q.i q.b, D.value q.k q.c,
        D.value j b] x) (s ∘ ![q.k, j, q.i]))
    have hH : Hm ≠ 0 := by
      intro h
      rw [h, mul_zero] at hIH
      norm_num at hIH
    have hF : Fm = Im / 2 := by
      have : (Fm - Im / 2) * Hm = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact absurd h hH
    rw [hF]
    unfold Totals.takeC
    nlinarith
  · obtain ⟨rF, hFH, hIH, -⟩ := lower_fee_facts reg hh Z w hun q ta hum h0 false
    refine le_trans ?_ (D.stage_mono j b C false (point 33 false (Or.inr ⟨rfl, rfl⟩)))
    have hmean : D.stageMean j b C false (fun x s => (Profile.single q).event 33 x s *
        D.extendFee q.i q.b false (w.zeroNeed q.i) (fun _ _ => 1) (1/2) x s) =
        8 * (D.mean (fun x s => ind (x (D.mark q.i) = 0) *
            D.extendFee q.i q.b false (w.zeroNeed q.i) (fun _ _ => 1) (1/2) x s) *
          D.mean (fun x s => jbLow q b C (observe ![D.mark q.k, D.value q.i q.b, D.value q.k q.c,
            D.value j b] x) (s ∘ ![q.k, j, q.i]))) := by
      unfold stageMean
      rw [show (fun x s => D.stage j b C false x s * ((Profile.single q).event 33 x s *
          D.extendFee q.i q.b false (w.zeroNeed q.i) (fun _ _ => 1) (1/2) x s)) =
          (fun x s => (ind (x (D.mark q.i) = 0) *
            D.extendFee q.i q.b false (w.zeroNeed q.i) (fun _ _ => 1) (1/2) x s) *
            jbLow q b C (observe ![D.mark q.k, D.value q.i q.b, D.value q.k q.c, D.value j b] x)
              (s ∘ ![q.k, j, q.i]))
          from funext fun x => funext fun s => by
            rw [← mul_assoc, stage_e33_low q (Z q.i) b C x s]
            ring]
      rw [D.mean_mul_readable rF hr4 ![q.k, j, q.i] inj3 hj3 (jbLow q b C)]
    have hIG : 8 * D.mean (fun x (_ : J → Bool) => ind (x (D.mark q.i) = 0)) *
        D.mean (fun x s => jbLow q b C (observe ![D.mark q.k, D.value q.i q.b, D.value q.k q.c,
          D.value j b] x) (s ∘ ![q.k, j, q.i])) = 1/32 := by
      have freq := (Profile.single q).type1_freq reg hh (code_single q hpc) b C false 33 (by decide)
      unfold stageMean at freq
      rw [show (fun x s => D.stage j b C false x s * (Profile.single q).event 33 x s) =
          (fun x s => ind (x (D.mark q.i) = 0) *
            jbLow q b C (observe ![D.mark q.k, D.value q.i q.b, D.value q.k q.c, D.value j b] x)
              (s ∘ ![q.k, j, q.i]))
          from funext fun x => funext fun s => stage_e33_low q (Z q.i) b C x s] at freq
      rw [D.mean_mul_readable rI hr4 ![q.k, j, q.i] inj3 hj3 (jbLow q b C)] at freq
      linarith
    rw [hmean]
    set Fm := D.mean (fun x s => ind (x (D.mark q.i) = 0) *
        D.extendFee q.i q.b false (w.zeroNeed q.i) (fun _ _ => 1) (1/2) x s)
    set Hm := D.mean (fun x s => lowerHigh q false (observe ![D.value q.i q.b] x) (s ∘ ![q.i]))
    set Im := D.mean (fun x (_ : J → Bool) => ind (x (D.mark q.i) = 0))
    set Gm := D.mean (fun x s => jbLow q b C (observe ![D.mark q.k, D.value q.i q.b, D.value q.k q.c,
        D.value j b] x) (s ∘ ![q.k, j, q.i]))
    have hH : Hm ≠ 0 := by
      intro h
      rw [h, mul_zero] at hIH
      norm_num at hIH
    have hF : Fm = Im / 2 := by
      have : (Fm - Im / 2) * Hm = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact absurd h hH
    rw [hF]
    unfold Totals.takeB
    nlinarith


/-! ## DonorTopBounds -/

theorem donor_pair_bounds (reg : D.Regular) (hh : D.Distinct) (Z : D.Family)
    (w : OwnerPlan Z) {j : J} (q : D.SinglePair j) (hpc : ¬ D.pairedChild j)
    (hlo : D.Below (D.ht q.i) (D.mark q.k)) {u v : A}
    (hu : D.Below (D.ht q.i) u) (hv : D.Below (D.ht q.i) v)
    (pays : ∀ x s, D.symbol x s q.i q.b = 5 ∧ D.symbol x s q.k q.c = 5 ∨
        D.symbol x s q.i q.b = 3 ∧ D.symbol x s q.k q.c = 3 →
      x u = 0 → x v = 0 → 1 ≤ w.src j q.k q.c x s + w.src j q.i q.b x s)
    (hα : (w.numbers j).α ≤ 64) (hβ : (w.numbers j).β ≤ 64) (b C : Bool) :
    (w.numbers j).takeC ≤
        D.stageMean j b C (!C)
          (panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b)) ∧
      (w.numbers j).takeB ≤
        D.stageMean j b C false
          (panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b)) := by
  have point : ∀ (k : ℕ) (hk : k = 55 ∨ k = 33) x s,
      (Profile.single q).event k x s * ind (x u = 0 ∧ x v = 0) ≤
      panelExcess (Profile.single q) k (w.src j q.k q.c) (w.src j q.i q.b) x s := by
    intro k hk x s
    unfold panelExcess clipSum
    by_cases he : ((Profile.single q).item x s).key = k
    · have ev : (Profile.single q).event k x s = 1 := by simp [Profile.event, ind, he]
      rw [ev, one_mul, one_mul]
      by_cases hit : x u = 0 ∧ x v = 0
      · have e : ind (x u = 0 ∧ x v = 0) = 1 := by simp [ind,hit]
        rw [e]
        refine le_min le_rfl (pays x s ?_ hit.1 hit.2)
        rcases hk with rfl | rfl
        · exact Or.inl ((key55_iff q x s).mp he)
        · exact Or.inr ((key33_iff q x s).mp he)
      · have e : ind (x u = 0 ∧ x v = 0) = 0 := by simp [ind,hit]
        rw [e]
        exact le_min zero_le_one (add_nonneg (w.src_range j q.k q.c x s).1
          (w.src_range j q.i q.b x s).1)
    · have ev : (Profile.single q).event k x s = 0 := by simp [Profile.event, ind, he]
      rw [ev, zero_mul, zero_mul]
  constructor
  · refine le_trans ?_ (D.stage_mono j b C (!C) (point 55 (Or.inl rfl)))
    refine le_trans ?_ (donor_pair_mass reg hh q hpc hlo hu hv b C true)
    unfold Totals.takeC
    linarith
  · refine le_trans ?_ (D.stage_mono j b C false (point 33 (Or.inr rfl)))
    refine le_trans ?_ (donor_pair_mass reg hh q hpc hlo hu hv b C false)
    unfold Totals.takeB
    linarith

theorem meanBounds_marked_zero (reg : D.Regular) (hh : D.Distinct) (Z : D.Family)
    (w : OwnerPlan Z) (hw : NeedsReadable w) (hfr : FullRegimeNeed w)
    {j : J} (q : D.SinglePair j) (hpc : ¬ D.pairedChild j)
    {m : ℕ} (tm : D.Top m (D.mark q.k)) (hml : m < D.ht q.i)
    {M : J}
    (hz : (D.Top (D.ht M) (D.mark q.k) ∧ number (Z q.k).code = 0) ∨
          (D.Top (D.ht M) (D.mark q.i) ∧ number (Z q.i).code = 0))
    (hα : (w.numbers j).α ≤ 64) (hβ : (w.numbers j).β ≤ 64) (b C : Bool) :
    (w.numbers j).takeC ≤
        D.stageMean j b C (!C)
          (panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b)) ∧
      (w.numbers j).takeB ≤
        D.stageMean j b C false
          (panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b)) := by
  have hlo := below_of_top_lt tm hml
  have high (p : J) (hp : D.Top (D.ht M) (D.mark p))
      (low : D.Below (D.ht q.i) (D.mark p)) :
      D.Below (D.ht q.i) (D.mark p + D.value M true) ∧ D.Below (D.ht q.i) (D.mark M) := by
    have hM := D.lower_top hp low
    exact ⟨D.below_add low (below_of_top_lt (D.top M true) hM),
      fun t ht => D.mark_lower M t (by omega)⟩
  have states (x : Mask A) (s : J → Bool)
      (st : D.symbol x s q.i q.b = 5 ∧ D.symbol x s q.k q.c = 5 ∨
        D.symbol x s q.i q.b = 3 ∧ D.symbol x s q.k q.c = 3) :
      (x (D.mark q.i) = 0 ∧ s q.i ≠ q.b) ∧ (x (D.mark q.k) = 0 ∧ s q.k ≠ q.c) := by
    rcases st with ⟨ha,hp⟩ | ⟨ha,hp⟩
    · obtain ⟨a,_,d⟩ := symbol_five.mp ha
      obtain ⟨a',_,d'⟩ := symbol_five.mp hp
      exact ⟨⟨a,d⟩,a',d'⟩
    · obtain ⟨a,_,d⟩ := symbol_three.mp ha
      obtain ⟨a',_,d'⟩ := symbol_three.mp hp
      exact ⟨⟨a,d⟩,a',d'⟩
  rcases hz with ⟨top,h0⟩ | ⟨top,h0⟩
  · obtain ⟨hu,hv⟩ := high q.k top hlo
    refine donor_pair_bounds reg hh Z w q hpc hlo hu hv ?_ hα hβ b C
    intro x s st f1 f2
    obtain ⟨_,a,b'⟩ := states x s st
    have h1 := src_upper_one reg hh Z w hw hfr q true top h0 a b' f1 f2
    exact h1.trans (le_add_of_nonneg_right (w.src_range j q.i q.b x s).1)
  · obtain ⟨hu,hv⟩ := high q.i top (D.mark_lower q.i)
    refine donor_pair_bounds reg hh Z w q hpc hlo hu hv ?_ hα hβ b C
    intro x s st f1 f2
    obtain ⟨⟨a,b'⟩,_⟩ := states x s st
    have h1 := src_lower_one reg hh Z w hw hfr q true top h0 a b' f1 f2
    exact h1.trans (le_add_of_nonneg_left (w.src_range j q.k q.c x s).1)

theorem meanC_upper_free (reg : D.Regular) (hh : D.Distinct) (Z : D.Family) (w : OwnerPlan Z)
    {j : J} (q : D.SinglePair j) (hpc : ¬ D.pairedChild j) (G : FreeRead (Z q.k))
    (hcode : number (Z q.k).code ≠ 0) (b C : Bool)
    (inj : Function.Injective (Sum.elim G.coins ![q.i, j]))
    (fresh : D.Fresh (Sum.elim G.rows ![D.mark q.i, D.value q.i q.b, D.value j b]))
    (hfl : ∀ x s, x (D.mark q.k) = 0 → s q.k ≠ q.c →
      ¬ (number (Z q.k).code = 100 ∧ ((Z q.k).item x s).key = 33) → 0 ≤ w.floor q.k q.c x s) :
    lowC (Z q.k).code / 32 ≤
      D.stageMean j b C (!C)
        (panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b)) := by
  have e4 : D.ht q.k < D.ht j := q.below
  have hji : j ≠ q.k := fun e => by have := congrArg D.ht e; omega
  let T : Draw J A := fun x s => tableSource (Z q.k).code ((Z q.k).read x s)
  have point : ∀ x s, (Profile.single q).event 55 x s * T x s ≤
      panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b) x s := by
    intro x s
    unfold panelExcess clipSum
    by_cases he : ((Profile.single q).item x s).key = 55
    · have ev : (Profile.single q).event 55 x s = 1 := by simp [Profile.event, ind, he]
      rw [ev, one_mul, one_mul]
      obtain ⟨_, h1⟩ := (key55_iff q x s).mp he
      obtain ⟨act, _, hn⟩ := symbol_five.mp h1
      have hco : flip j s ∘ G.coins = s ∘ G.coins := by
        funext u
        have hu : G.coins u ≠ j := fun e => by
          have := G.coin_le u
          rw [e] at this
          omega
        simp [flip, hu]
      have blind : (Z q.k).read x (flip j s) = (Z q.k).read x s := by
        rw [G.read_eq, G.read_eq, hco]
      have hn' : flip j s q.k ≠ q.c := by
        simp only [flip, ite_eq_right hji.symm]
        exact hn
      have hsrc := src_ge_table_all Z w hji act hn blind (hfl x s act hn)
        (hfl x (flip j s) act hn')
      have r0 := (w.src_range j q.i q.b x s).1
      have r1 := (w.src_range j q.k q.c x s).2
      exact hsrc.trans (le_min r1 (by linarith))
    · have ev : (Profile.single q).event 55 x s = 0 := by simp [Profile.event, ind, he]
      rw [ev, zero_mul, zero_mul]
  refine le_trans ?_ (D.stage_mono j b C (!C) point)
  exact meanC_upper_table reg hh Z q hpc G hcode b C inj fresh

theorem meanB_upper_free (reg : D.Regular) (hh : D.Distinct) (Z : D.Family) (w : OwnerPlan Z)
    {j : J} (q : D.SinglePair j) (hpc : ¬ D.pairedChild j) (G : FreeRead (Z q.k))
    (hcode : number (Z q.k).code ≠ 0) (b C : Bool)
    (inj : Function.Injective (Sum.elim G.coins ![q.i, j]))
    (fresh : D.Fresh (Sum.elim G.rows ![D.mark q.i, D.value q.i q.b, D.value j b]))
    (hfl : ∀ x s, x (D.mark q.k) = 0 → s q.k ≠ q.c →
      ¬ (number (Z q.k).code = 100 ∧ ((Z q.k).item x s).key = 33) → 0 ≤ w.floor q.k q.c x s) :
    (7/32 : ℝ) / 32 ≤
      D.stageMean j b C false
        (panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b)) := by
  have e4 : D.ht q.k < D.ht j := q.below
  have hji : j ≠ q.k := fun e => by have := congrArg D.ht e; omega
  let T : Draw J A := fun x s => tableSource (Z q.k).code ((Z q.k).read x s)
  have point : ∀ x s, (Profile.single q).event 33 x s * T x s ≤
      panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b) x s := by
    intro x s
    unfold panelExcess clipSum
    by_cases he : ((Profile.single q).item x s).key = 33
    · have ev : (Profile.single q).event 33 x s = 1 := by simp [Profile.event, ind, he]
      rw [ev, one_mul, one_mul]
      obtain ⟨_, h1⟩ := (key33_iff q x s).mp he
      obtain ⟨act, _, hn⟩ := symbol_three.mp h1
      have hco : flip j s ∘ G.coins = s ∘ G.coins := by
        funext u
        have hu : G.coins u ≠ j := fun e => by
          have := G.coin_le u
          rw [e] at this
          omega
        simp [flip, hu]
      have blind : (Z q.k).read x (flip j s) = (Z q.k).read x s := by
        rw [G.read_eq, G.read_eq, hco]
      have hn' : flip j s q.k ≠ q.c := by
        simp only [flip, ite_eq_right hji.symm]
        exact hn
      have hsrc := src_ge_table_all Z w hji act hn blind (hfl x s act hn)
        (hfl x (flip j s) act hn')
      have r0 := (w.src_range j q.i q.b x s).1
      have r1 := (w.src_range j q.k q.c x s).2
      exact hsrc.trans (le_min r1 (by linarith))
    · have ev : (Profile.single q).event 33 x s = 0 := by simp [Profile.event, ind, he]
      rw [ev, zero_mul, zero_mul]
  refine le_trans ?_ (D.stage_mono j b C false point)
  exact meanB_upper_table reg hh Z q hpc G hcode b C inj fresh

theorem meanBounds_upper_represented (reg : D.Regular) (hh : D.Distinct)
    (Z : D.Family) (w : OwnerPlan Z) {j : J} (q : D.SinglePair j)
    (hpc : ¬ D.pairedChild j) {m T : ℕ} (tm : D.Top m (D.mark q.k))
    (ta : D.Top T (D.mark q.i)) (hlt : m < T) (hnz : number (Z q.k).code ≠ 0)
    (hα : (w.numbers j).α ≤ 64) (hβ : (w.numbers j).β ≤ 56) (b C : Bool) :
    (w.numbers j).takeC ≤
        D.stageMean j b C (!C)
          (panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b)) ∧
      (w.numbers j).takeB ≤
        D.stageMean j b C false
          (panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b)) := by
  have hl : lowerTop (Z q.k) < T := by
    rw [D.unique_top (profile_top_nz (Z q.k) hnz) tm]
    exact hlt
  obtain ⟨G, inj, fr⟩ := upper_panel_free (Z := Z) hh q ta hnz hl b
  have hfl : ∀ x s, x (D.mark q.k) = 0 → s q.k ≠ q.c →
      ¬ (number (Z q.k).code = 100 ∧ ((Z q.k).item x s).key = 33) → 0 ≤ w.floor q.k q.c x s :=
    fun x s _ _ h33 => w.floor_nonneg q.k q.c x s h33
  have hC := meanC_upper_free reg hh Z w q hpc G hnz b C inj fr hfl
  have hB := meanB_upper_free reg hh Z w q hpc G hnz b C inj fr hfl
  have hL : (1:ℝ)/4 ≤ lowC (Z q.k).code := by
    unfold lowC
    split_ifs <;> norm_num
  constructor
  · unfold Totals.takeC
    linarith
  · unfold Totals.takeB
    linarith

theorem meanBounds_unequal_tops (reg : D.Regular) (hh : D.Distinct)
    (Z : D.Family) (w : OwnerPlan Z) (hw : NeedsReadable w)
    (hfr : FullRegimeNeed w) (hun : UnmarkedNeed w) {j : J} (q : D.SinglePair j)
    (hpc : ¬ D.pairedChild j) {m T : ℕ} (tm : D.Top m (D.mark q.k))
    (ta : D.Top T (D.mark q.i)) (hne : m ≠ T) (hml : m < D.ht q.i)
    (hα : (w.numbers j).α ≤ 64) (hβ : (w.numbers j).β ≤ 56) (b C : Bool) :
    (w.numbers j).takeC ≤
        D.stageMean j b C (!C)
          (panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b)) ∧
      (w.numbers j).takeB ≤
        D.stageMean j b C false
          (panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b)) := by
  rcases lt_or_gt_of_ne hne with hT | hT
  · by_cases h0 : number (Z q.k).code = 0
    · exact meanBounds_upper_zero reg hh Z w hw hfr hun q hpc tm h0 hml ta hT hα
        (by linarith) b C
    · exact meanBounds_upper_represented reg hh Z w q hpc tm ta hT h0 hα hβ b C
  · by_cases h0 : number (Z q.i).code = 0
    · by_cases hm : ∃ M : J, D.ht M = T
      · obtain ⟨M, hM⟩ := hm
        subst hM
        exact meanBounds_marked_zero reg hh Z w hw hfr q hpc tm hml
          (Or.inr ⟨ta,h0⟩) hα (by linarith) b C
      · push Not at hm
        exact meanBounds_lower_unmarked reg hh Z w hw hun q hpc ta hm h0 tm hT hml
          (by linarith) (by linarith) b C
    · have hl : lowerTop (Z q.i) < m := by
        rw [D.unique_top (profile_top_nz (Z q.i) h0) ta]
        exact hT
      exact meanBounds_free_or_mid reg hh Z w hw q hpc tm (Or.inr ⟨hml,h0,hl⟩) hα hβ b C

def SingletonBudget {Z : D.Family} (w : OwnerPlan Z) : Prop :=
  ∀ (k : J) (m : ℕ), number (Z k).code = 0 → D.Top m (D.mark k) → (∀ M : J, D.ht M ≠ m) →
    ∀ b, D.stageMean k b true false (w.zeroNeed k) ≤ 7/16 ∧
      (D.stageMean k b true false (w.zeroNeed k) = 0 ∨
       ∃ i d, D.ht i < D.ht k ∧ ∀ (x : Mask A) (s : J → Bool),
       x (D.mark k) = 0 → x (D.mark i) = 0 → x (D.value i d) = 0 → s i = d →
       w.zeroNeed k x s = 1)

theorem singleton_source (reg : D.Regular) (hh : D.Distinct) (Z : D.Family)
    (w : OwnerPlan Z) (hw : NeedsReadable w) {j k : J} (b : Bool)
    (hk : D.ht k < D.ht j) (h0 : number (Z k).code = 0)
    (budget : D.stageMean k b true false (w.zeroNeed k) ≤ 7/16)
    {x : Mask A} {s : J → Bool} (he : D.symbol x s k b = 5) :
    1/9 ≤ w.src j k b x s ∧
    (D.stageMean k b true false (w.zeroNeed k) = 0 → 1/2 ≤ w.src j k b x s) ∧
    (w.zeroNeed k x s = 1 → 1 ≤ w.src j k b x s) := by
  obtain ⟨a,c,n⟩ := symbol_five.mp he
  have fe := src_ge_fee_zero reg hh Z w hw b true hk h0 a (by simp [c]) n
  unfold extendFee at fe
  rw [stage_one reg hh (Z k) b true] at fe
  dsimp only at fe
  have hμ : (1:ℝ)/9 ≤ (1/2 - D.stageMean k b true false (w.zeroNeed k)) /
      (1 - D.stageMean k b true false (w.zeroNeed k)) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hr := w.zeroRange k x s
  refine ⟨?_, ?_, ?_⟩
  · exact le_trans (by nlinarith [mul_le_mul_of_nonneg_right hμ (sub_nonneg.mpr hr.2)]) fe
  · intro h
    rw [h] at fe
    linarith
  · intro h
    rw [h] at fe
    linarith

theorem meanBounds_common_unmarked (reg : D.Regular) (hh : D.Distinct)
    (Z : D.Family) (w : OwnerPlan Z) (hw : NeedsReadable w)
    (hb : SingletonBudget w) {j : J} (q : D.SinglePair j)
    (hpc : ¬ D.pairedChild j) {m : ℕ} (tm : D.Top m (D.mark q.k))
    (ta : D.Top m (D.mark q.i)) (hm : ∀ M : J, D.ht M ≠ m)
    (hα : (w.numbers j).α ≤ 64) (hβ : (w.numbers j).β = 0) (b C : Bool) :
    (w.numbers j).takeC ≤
        D.stageMean j b C (!C)
          (panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b)) ∧
      (w.numbers j).takeB ≤
        D.stageMean j b C false
          (panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b)) := by
  have e3 := q.earlier
  have e4 := q.below
  have hml := D.lower_top ta (D.mark_lower q.i)
  have l0 := zero_unmarked (Z := Z) ta hm
  have u0 := zero_unmarked (Z := Z) tm hm
  obtain ⟨lb,he⟩ := hb q.i m l0 ta hm q.b
  obtain ⟨ub,_⟩ := hb q.k m u0 tm hm q.c
  have lower := @singleton_source I J A _ _ D _ reg hh Z w hw j q.i q.b
    (e3.trans e4) l0 lb
  have upper := @singleton_source I J A _ _ D _ reg hh Z w hw j q.k q.c e4 u0 ub
  constructor
  · let E := (Profile.single q).event 55
    let X := panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b)
    have freq : D.stageMean j b C (!C) E = 1/32 :=
      (Profile.single q).type1_freq reg hh (code_single q hpc) b C (!C) 55 (by decide)
    change (w.numbers j).takeC ≤ D.stageMean j b C (!C) X
    unfold Totals.takeC
    rcases he with he | ⟨t,d,hlt,he⟩
    · have point : ∀ x s, (1:ℝ)/2 * E x s ≤ X x s := by
        intro x s
        by_cases hk : ((Profile.single q).item x s).key = 55
        · have ev : E x s = 1 := by simp [E,Profile.event,ind,hk]
          obtain ⟨h1,h2⟩ := (key55_iff q x s).mp hk
          change (1:ℝ)/2 * E x s ≤ E x s * min 1 (w.src j q.k q.c x s + w.src j q.i q.b x s)
          rw [ev,mul_one,one_mul]
          exact le_min (by norm_num) (by linarith [(lower h1).2.1 he,(upper h2).1])
        · simp [X,E,panelExcess,Profile.event,ind,hk]
      have hh' := D.stage_mono j b C (!C) point
      rw [D.stage_mul,freq] at hh'
      linarith
    · have htj : t ≠ j := fun e => by have := congrArg D.ht e; omega
      have hti : q.i ≠ t := fun e => by have := congrArg D.ht e; omega
      have htk : q.k ≠ t := fun e => by have := congrArg D.ht e; omega
      let T : Draw J A := fun x s => E x s * ind (x (D.mark t) = 0 ∧ x (D.value t d) = 0)
      have mass : 1/128 ≤ D.stageMean j b C (!C) T :=
        donor_pair_mass reg hh q hpc (below_of_top_lt tm hml)
          (fun k hk => D.mark_lower t k (by omega)) (below_of_top_lt (D.top t d) hlt) b C true
      have event (x : Mask A) (s : J → Bool) :
          ((Profile.single q).item x (flip t s)).key = 55 ↔
          ((Profile.single q).item x s).key = 55 := by
        rw [key55_iff,key55_iff]
        simp [symbol,flip,hti,htk]
      have point : ∀ x s, (4:ℝ)/9 * E x s + 7/9 * T x s ≤ X x s + X x (flip t s) := by
        intro x s
        by_cases hk : ((Profile.single q).item x s).key = 55
        · have hk' := (event x s).mpr hk
          have base (s' : J → Bool) (hs : ((Profile.single q).item x s').key = 55) :
              2/9 ≤ X x s' ∧ (x (D.mark t) = 0 → x (D.value t d) = 0 → s' t = d → 1 ≤ X x s') := by
            obtain ⟨h1,h2⟩ := (key55_iff q x s').mp hs
            have ev : (Profile.single q).event 55 x s' = 1 := by simp [Profile.event,ind,hs]
            unfold X panelExcess clipSum
            rw [ev,one_mul]
            constructor
            · exact le_min (by norm_num) (by linarith [(lower h1).1, (upper h2).1])
            intro h₁ h₂ h₃
            have hit := he x s' (symbol_five.mp h1).1 h₁ h₂ h₃
            exact le_min le_rfl (by linarith [(lower h1).2.2 hit, (upper h2).1])
          obtain ⟨bs,hs⟩ := base s hk
          obtain ⟨bf,hf⟩ := base (flip t s) hk'
          have ev : E x s = 1 := by simp [E,Profile.event,ind,hk]
          unfold T
          rw [ev]
          by_cases hit : x (D.mark t) = 0 ∧ x (D.value t d) = 0
          · rw [show ind (x (D.mark t) = 0 ∧ x (D.value t d) = 0) = 1 by simp [ind,hit]]
            by_cases hd : s t = d
            · linarith only [hs hit.1 hit.2 hd,bf]
            · have hf' : flip t s t = d := by
                simp only [flip,ite_true]
                cases h : s t <;> cases d <;> simp_all
              linarith only [hf hit.1 hit.2 hf',bs]
          · rw [show ind (x (D.mark t) = 0 ∧ x (D.value t d) = 0) = 0 by simp [ind,hit]]
            linarith only [bs,bf]
        · have hk' := mt (event x s).mp hk
          simp [T,E,X,panelExcess,Profile.event,ind,hk,hk']
      have hh' := D.stage_mono j b C (!C) point
      rw [D.stage_add,D.stage_mul,D.stage_mul,D.stage_add,stage_flip htj,freq] at hh'
      linarith only [hh',hα,mass]
  · apply meanB_of_beta_zero (w.numbers j) hβ j b C
    intro x s
    apply mul_nonneg (ind_nonneg _)
    exact le_min zero_le_one
      (add_nonneg (w.src_range j q.k q.c x s).1 (w.src_range j q.i q.b x s).1)

end Reservations.Selection.System.Transfer
#print axioms Reservations.Selection.System.Transfer.meanBounds_common_unmarked
