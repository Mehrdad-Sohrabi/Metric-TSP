import Reservations.TransferFree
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

/-! ## FullRegimeCover -/

def FullRegimeNeed {Z : D.Family} (w : OwnerPlan Z) : Prop :=
  ∀ (k M : J) (bM : Bool) (x : Mask A) (s : J → Bool), number (Z k).code = 0 →
    D.Top (D.ht M) (D.mark k) → x (D.mark k) = 0 → x (D.mark k + D.value M bM) = 0 →
    x (D.mark M) = 0 → w.zeroNeed k x s = 1

theorem src_upper_one (reg : D.Regular) (hh : D.Distinct) (Z : D.Family) (w : OwnerPlan Z)
    (hw : NeedsReadable w) (hfr : FullRegimeNeed w) {j : J} (q : D.SinglePair j) {M : J}
    (bM : Bool) (top : D.Top (D.ht M) (D.mark q.k)) (h0 : number (Z q.k).code = 0)
    {x : Mask A} {s : J → Bool} (act : x (D.mark q.k) = 0) (hn : s q.k ≠ q.c)
    (f1 : x (D.mark q.k + D.value M bM) = 0) (f2 : x (D.mark M) = 0) :
    1 ≤ w.src j q.k q.c x s := by
  have e4 : D.ht q.k < D.ht j := q.below
  obtain ⟨no, hp⟩ := code_zero_empty h0
  set C' := decide (x (D.value q.k q.c) = 0)
  have hsrc := src_ge_fee_zero reg hh Z w hw (l := j) (i := q.k) q.c C' e4 h0 act rfl hn
  have lo := w.zeroBudget q.k no hp q.c C'
  have hi : (1/2 : ℝ) ≤ D.stageMean q.k q.c C' false (fun _ _ => 1) := by
    have h8 := (Z q.k).mean_addr reg hh ((if C' then (0:F) else 1), (0:F), (Z q.k).zero != q.c)
    unfold stageMean
    simp only [mul_one]
    rw [show (fun x s => D.stage q.k q.c C' false x s) = (fun x s => if (Z q.k).addr x s =
        ((if C' then (0:F) else 1), (0:F), (Z q.k).zero != q.c) then (1:ℝ) else 0) from
      funext fun x => funext fun s => stage_addr (Z q.k) q.c C' x s, h8]
    norm_num
  have hb := (D.extend_bounds (fun x s => (w.zeroRange q.k x s).2) lo hi x s).1
  have hg : w.zeroNeed q.k x s = 1 := hfr q.k M bM x s h0 top act f1 f2
  linarith

theorem meanBounds_upper_full (reg : D.Regular) (hh : D.Distinct) (Z : D.Family)
    (w : OwnerPlan Z) (hw : NeedsReadable w) (hfr : FullRegimeNeed w) {j : J}
    (q : D.SinglePair j) (hpc : ¬ D.pairedChild j) {M : J}
    (top : D.Top (D.ht M) (D.mark q.k)) (h0 : number (Z q.k).code = 0)
    (hml : D.ht M < D.ht q.i) {T : ℕ} (ta : D.Top T (D.mark q.i)) (hT : D.ht M < T)
    (hα : (w.numbers j).α ≤ 64) (hβ : (w.numbers j).β ≤ 64) (b C : Bool) :
    (w.numbers j).takeC ≤
        D.stageMean j b C (!C)
          (panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b)) ∧
      (w.numbers j).takeB ≤
        D.stageMean j b C false
          (panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b)) := by
  have fresh := fresh_full_JC hh q true top hml ta hT b
  have inj := inj_kji q
  let FR : Draw J A := fun x _ => ind (x (D.mark q.k + D.value M true) = 0 ∧ x (D.mark M) = 0)
  have hFR : D.mean FR = 1/4 :=
    fresh_pair_zero_mean reg.complete (D.fresh_right fresh)
  have FRobs : ∀ x s, FR x s = fullFun (observe ![D.mark q.k + D.value M true, D.mark M] x)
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
      by_cases hf : x (D.mark q.k + D.value M true) = 0 ∧ x (D.mark M) = 0
      · have hfr1 : FR x s = 1 := ite_eq_left_of_eq_true 1 0 (eq_true hf)
        rw [hfr1]
        have act_n : x (D.mark q.k) = 0 ∧ s q.k ≠ q.c := by
          rcases hk with rfl | rfl
          · obtain ⟨_, h2⟩ := (key55_iff q x s).mp he
            obtain ⟨a1, _, a3⟩ := symbol_five.mp h2
            exact ⟨a1, a3⟩
          · obtain ⟨_, h2⟩ := (key33_iff q x s).mp he
            obtain ⟨a1, _, a3⟩ := symbol_three.mp h2
            exact ⟨a1, a3⟩
        have h1 := src_upper_one reg hh Z w hw hfr q true top h0 act_n.1 act_n.2 hf.1 hf.2
        have r1 := (w.src_range j q.i q.b x s).1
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
            fullFun (observe ![D.mark q.k + D.value M true, D.mark M] x)
              (s ∘ (Fin.elim0 : Fin 0 → J)))
          from funext fun x => funext fun s => by
            rw [← mul_assoc, stage_e55_jc q (Z q.i) b C x s, FRobs]]
      rw [D.mean_mul_sum reg.complete fresh inj]
      rw [show (D.mean fun x s => fullFun (observe ![D.mark q.k + D.value M true, D.mark M] x)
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
            fullFun (observe ![D.mark q.k + D.value M true, D.mark M] x)
              (s ∘ (Fin.elim0 : Fin 0 → J)))
          from funext fun x => funext fun s => by
            rw [← mul_assoc, stage_e33_jb q (Z q.i) b C x s, FRobs]]
      rw [D.mean_mul_sum reg.complete fresh inj]
      rw [show (D.mean fun x s => fullFun (observe ![D.mark q.k + D.value M true, D.mark M] x)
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


/-! ## GapNormal7 -/

theorem meanBounds_mid_span (reg : D.Regular) (hh : D.Distinct) (Z : D.Family) (w : OwnerPlan Z)
    {j : J} (q : D.SinglePair j) (hpc : ¬ D.pairedChild j) {q' : D.SinglePair q.i}
    (hZ : Z q.i = .single q') {m : ℕ} (top : D.Top m (D.mark q.k)) (hml : m < D.ht q.i)
    (hspan : ∀ u : Fin 4 → F, combination (D.pairRows q'.i q'.k q'.b q'.c) u ≠ D.mark q.k)
    (hα : (w.numbers j).α ≤ 64) (hβ : (w.numbers j).β ≤ 56) (b C : Bool) :
    (w.numbers j).takeC ≤
        D.stageMean j b C (!C)
          (panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b)) ∧
      (w.numbers j).takeB ≤
        D.stageMean j b C false
          (panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b)) := by
  have hcode : number (Z q.i).code ≠ 0 := by rw [hZ]; exact code_single_ne q'
  have fr : D.Fresh (Sum.elim (freeSingleAt hh hZ).rows
      ![D.mark q.k, D.value q.k q.c, D.value j b]) := fresh_of_not_span hh q q' top hml hspan b
  have hfl : ∀ x s, x (D.mark q.i) = 0 → s q.i ≠ q.b →
      ¬ (number (Z q.i).code = 100 ∧ ((Z q.i).item x s).key = 33) → 0 ≤ w.floor q.i q.b x s :=
    fun x s _ _ h33 => w.floor_nonneg q.i q.b x s h33
  have hC := meanC_rows_free reg hh Z w q hpc (freeSingleAt hh hZ) hcode b C fr hfl
  have hB := meanB_rows_free reg hh Z w q hpc (freeSingleAt hh hZ) hcode b C fr hfl
  have hl : (1:ℝ)/4 ≤ lowC (Z q.i).code := by
    unfold lowC
    split_ifs <;> norm_num
  constructor
  · unfold Totals.takeC
    linarith
  · unfold Totals.takeB
    linarith


/-! ## SpanRestricted -/

theorem meanBounds_span_restricted (reg : D.Regular) (hh : D.Distinct) (Z : D.Family)
    (w : OwnerPlan Z) {j : J} (q : D.SinglePair j) (hpc : ¬ D.pairedChild j)
    {q' : D.SinglePair q.i} (hZ : Z q.i = .single q')
    (hform : D.mark q.k = D.value q'.i q'.b + D.mark q'.k ∨ D.mark q.k = D.mark q'.i + D.mark q'.k)
    (hα : (w.numbers j).α ≤ 64) (hβ : (w.numbers j).β ≤ 56) (b C : Bool) :
    (w.numbers j).takeC ≤
        D.stageMean j b C (!C)
          (panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b)) ∧
      (w.numbers j).takeB ≤
        D.stageMean j b C false
          (panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b)) := by
  have e3 : D.ht q.i < D.ht q.k := q.earlier
  have e4 : D.ht q.k < D.ht j := q.below
  have hji : j ≠ q.i := fun e => by have := congrArg D.ht e; omega
  have fresh := fresh_span_rows hh q q' b
  have inj := inj_lower q q'
  set t := (Profile.single q').zero != q.b with ht
  let TS : Draw J A := fun x s => tableSource (Profile.single q').code ((Profile.single q').read x s)
  let G := freeSingleAt hh hZ
  have hlow : number (Z q.i).code < 330 := by rw [hZ]; exact code_single_lt q'
  -- the excess dominates the event times the lower table source
  have point : ∀ (k : ℕ) (hk : k = 55 ∨ k = 33) x s, (Profile.single q).event k x s * TS x s ≤
      panelExcess (Profile.single q) k (w.src j q.k q.c) (w.src j q.i q.b) x s := by
    intro k hk x s
    unfold panelExcess clipSum
    by_cases he : ((Profile.single q).item x s).key = k
    · have ev : (Profile.single q).event k x s = 1 := ite_eq_left_of_eq_true 1 0 (eq_true he)
      rw [ev, one_mul, one_mul]
      have act_n : x (D.mark q.i) = 0 ∧ s q.i ≠ q.b := by
        rcases hk with rfl | rfl
        · obtain ⟨h1, _⟩ := (key55_iff q x s).mp he
          obtain ⟨a1, _, a3⟩ := symbol_five.mp h1
          exact ⟨a1, a3⟩
        · obtain ⟨h1, _⟩ := (key33_iff q x s).mp he
          obtain ⟨a1, _, a3⟩ := symbol_three.mp h1
          exact ⟨a1, a3⟩
      have hco : flip j s ∘ G.coins = s ∘ G.coins := by
        funext u
        have hu : G.coins u ≠ j := fun e => by
          have := G.coin_le u
          rw [e] at this
          omega
        simp [flip, hu]
      have blind : (Z q.i).read x (flip j s) = (Z q.i).read x s := by
        rw [G.read_eq, G.read_eq, hco]
      have hn' : flip j s q.i ≠ q.b := by
        simp only [flip, ite_eq_right hji.symm]
        exact act_n.2
      have hsrc := src_ge_table_all Z w hji act_n.1 act_n.2 blind
        (fun h33 => w.floor_nonneg q.i q.b x s h33)
        (fun h33 => w.floor_nonneg q.i q.b x (flip j s) h33)
      rw [hZ] at hsrc
      have r0 := (w.src_range j q.k q.c x s).1
      have r1 := (w.src_range j q.i q.b x s).2
      exact hsrc.trans (le_min r1 (by linarith))
    · have ev : (Profile.single q).event k x s = 0 := ite_eq_right_of_eq_false 1 0 (eq_false he)
      rw [ev, zero_mul, zero_mul]
  obtain ⟨thC, thB⟩ := span_thresholds q' q.k
  obtain ⟨tC, lC⟩ := spanOK_get thC t
  obtain ⟨tB, lB⟩ := spanOK_get thB t
  constructor
  · refine le_trans ?_ (D.stage_mono j b C (!C) (point 55 (Or.inl rfl)))
    obtain ⟨h1, h2⟩ := rawLink_samples reg hh q' 2 (Or.inr rfl) t (spanTest q' q.k)
    rw [activeDatum_two] at h1 h2
    have hmean : D.stageMean j b C (!C) (fun x s => (Profile.single q).event 55 x s * TS x s) =
        8 * (D.mean (fun x s => lowerT q' ((0:F), (0:F), t) (spanTest q' q.k)
            (tableSource (Profile.single q').code)
            (observe (D.singleRows q.i q'.i q'.k q'.zero q'.b q'.c) x) (s ∘ ![q.i, q'.i, q'.k])) *
          D.mean (fun x s => ownerC2 q b C (observe ![D.value q.k q.c, D.value j b] x)
            (s ∘ ![q.k, j]))) := by
      unfold stageMean
      rw [show (fun x s => D.stage j b C (!C) x s * ((Profile.single q).event 55 x s * TS x s)) =
          (fun x s => lowerT q' ((0:F), (0:F), t) (spanTest q' q.k)
              (tableSource (Profile.single q').code)
              (observe (D.singleRows q.i q'.i q'.k q'.zero q'.b q'.c) x) (s ∘ ![q.i, q'.i, q'.k]) *
            ownerC2 q b C (observe ![D.value q.k q.c, D.value j b] x) (s ∘ ![q.k, j]))
          from funext fun x => funext fun s =>
            stage_e55_span q q' hform b C (tableSource (Profile.single q').code) x s]
      rw [D.mean_mul_sum reg.complete fresh inj]
    have hlowm : 8 * D.mean (fun x s => lowerT q' ((0:F), (0:F), t) (spanTest q' q.k)
        (tableSource (Profile.single q').code)
        (observe (D.singleRows q.i q'.i q'.k q'.zero q'.b q'.c) x) (s ∘ ![q.i, q'.i, q'.k])) =
        (DonorPanels.total ((sampleS (Profile.single q').code 2 t).filter
          (fun e => spanTest q' q.k e.1)) (fun e => DonorPanels.clip e.2.2) : ℝ) / 50000000000 / 32 := by
      rw [← h1]
      congr 1
      apply congrArg D.mean
      funext x s
      exact lowerT_observe q' _ _ _ x s
    have hown : D.mean (fun x s => ownerC2 q b C (observe ![D.value q.k q.c, D.value j b] x)
        (s ∘ ![q.k, j])) = 1/16 := by
      have freq := (Profile.single q).type1_freq reg hh (code_single q hpc) b C (!C) 55 (by decide)
      unfold stageMean at freq
      rw [show (fun x s => D.stage j b C (!C) x s * (Profile.single q).event 55 x s) =
          (fun x s => lowerT q' ((0:F), (0:F), t) (spanTest q' q.k) (fun _ => 1)
              (observe (D.singleRows q.i q'.i q'.k q'.zero q'.b q'.c) x) (s ∘ ![q.i, q'.i, q'.k]) *
            ownerC2 q b C (observe ![D.value q.k q.c, D.value j b] x) (s ∘ ![q.k, j]))
          from funext fun x => funext fun s => by
            have := stage_e55_span q q' hform b C (fun _ => 1) x s
            simpa only [mul_one] using this] at freq
      rw [D.mean_mul_sum reg.complete fresh inj] at freq
      have hc : 8 * D.mean (fun x s => lowerT q' ((0:F), (0:F), t) (spanTest q' q.k) (fun _ => 1)
          (observe (D.singleRows q.i q'.i q'.k q'.zero q'.b q'.c) x) (s ∘ ![q.i, q'.i, q'.k])) =
          1/2 := by
        rw [show (fun x s => lowerT q' ((0:F), (0:F), t) (spanTest q' q.k) (fun _ => 1)
            (observe (D.singleRows q.i q'.i q'.k q'.zero q'.b q'.c) x) (s ∘ ![q.i, q'.i, q'.k])) =
            (fun x s => if (Profile.single q').addr x s = ((0:F), (0:F), t) ∧
              spanTest q' q.k (rawBitsS (observe (D.singleRows q.i q'.i q'.k q'.zero q'.b q'.c) x)) =
                true then (1:ℝ) else 0)
            from funext fun x => funext fun s => lowerT_observe q' _ _ _ x s, h2, lC]
        norm_num
      nlinarith
    rw [hmean, hown]
    have ht' : (200000000000 : ℝ) ≤ (DonorPanels.total ((sampleS (Profile.single q').code 2 t).filter
        (fun e => spanTest q' q.k e.1)) (fun e => DonorPanels.clip e.2.2) : ℝ) := by
      exact_mod_cast tC
    unfold Totals.takeC
    nlinarith
  · refine le_trans ?_ (D.stage_mono j b C false (point 33 (Or.inr rfl)))
    obtain ⟨h1, h2⟩ := rawLink_samples reg hh q' 1 (Or.inl rfl) t (spanTest q' q.k)
    rw [activeDatum_one] at h1 h2
    have hmean : D.stageMean j b C false (fun x s => (Profile.single q).event 33 x s * TS x s) =
        8 * (D.mean (fun x s => lowerT q' ((1:F), (0:F), t) (spanTest q' q.k)
            (tableSource (Profile.single q').code)
            (observe (D.singleRows q.i q'.i q'.k q'.zero q'.b q'.c) x) (s ∘ ![q.i, q'.i, q'.k])) *
          D.mean (fun x s => ownerB2 q b C (observe ![D.value q.k q.c, D.value j b] x)
            (s ∘ ![q.k, j]))) := by
      unfold stageMean
      rw [show (fun x s => D.stage j b C false x s * ((Profile.single q).event 33 x s * TS x s)) =
          (fun x s => lowerT q' ((1:F), (0:F), t) (spanTest q' q.k)
              (tableSource (Profile.single q').code)
              (observe (D.singleRows q.i q'.i q'.k q'.zero q'.b q'.c) x) (s ∘ ![q.i, q'.i, q'.k]) *
            ownerB2 q b C (observe ![D.value q.k q.c, D.value j b] x) (s ∘ ![q.k, j]))
          from funext fun x => funext fun s =>
            stage_e33_span q q' hform b C (tableSource (Profile.single q').code) x s]
      rw [D.mean_mul_sum reg.complete fresh inj]
    have hlowm : 8 * D.mean (fun x s => lowerT q' ((1:F), (0:F), t) (spanTest q' q.k)
        (tableSource (Profile.single q').code)
        (observe (D.singleRows q.i q'.i q'.k q'.zero q'.b q'.c) x) (s ∘ ![q.i, q'.i, q'.k])) =
        (DonorPanels.total ((sampleS (Profile.single q').code 1 t).filter
          (fun e => spanTest q' q.k e.1)) (fun e => DonorPanels.clip e.2.2) : ℝ) / 50000000000 / 32 := by
      rw [← h1]
      congr 1
      apply congrArg D.mean
      funext x s
      exact lowerT_observe q' _ _ _ x s
    have hown : D.mean (fun x s => ownerB2 q b C (observe ![D.value q.k q.c, D.value j b] x)
        (s ∘ ![q.k, j])) = 1/16 := by
      have freq := (Profile.single q).type1_freq reg hh (code_single q hpc) b C false 33 (by decide)
      unfold stageMean at freq
      rw [show (fun x s => D.stage j b C false x s * (Profile.single q).event 33 x s) =
          (fun x s => lowerT q' ((1:F), (0:F), t) (spanTest q' q.k) (fun _ => 1)
              (observe (D.singleRows q.i q'.i q'.k q'.zero q'.b q'.c) x) (s ∘ ![q.i, q'.i, q'.k]) *
            ownerB2 q b C (observe ![D.value q.k q.c, D.value j b] x) (s ∘ ![q.k, j]))
          from funext fun x => funext fun s => by
            have := stage_e33_span q q' hform b C (fun _ => 1) x s
            simpa only [mul_one] using this] at freq
      rw [D.mean_mul_sum reg.complete fresh inj] at freq
      have hc : 8 * D.mean (fun x s => lowerT q' ((1:F), (0:F), t) (spanTest q' q.k) (fun _ => 1)
          (observe (D.singleRows q.i q'.i q'.k q'.zero q'.b q'.c) x) (s ∘ ![q.i, q'.i, q'.k])) =
          1/2 := by
        rw [show (fun x s => lowerT q' ((1:F), (0:F), t) (spanTest q' q.k) (fun _ => 1)
            (observe (D.singleRows q.i q'.i q'.k q'.zero q'.b q'.c) x) (s ∘ ![q.i, q'.i, q'.k])) =
            (fun x s => if (Profile.single q').addr x s = ((1:F), (0:F), t) ∧
              spanTest q' q.k (rawBitsS (observe (D.singleRows q.i q'.i q'.k q'.zero q'.b q'.c) x)) =
                true then (1:ℝ) else 0)
            from funext fun x => funext fun s => lowerT_observe q' _ _ _ x s, h2, lB]
        norm_num
      nlinarith
    rw [hmean, hown]
    have ht' : (175000000000 : ℝ) ≤ (DonorPanels.total ((sampleS (Profile.single q').code 1 t).filter
        (fun e => spanTest q' q.k e.1)) (fun e => DonorPanels.clip e.2.2) : ℝ) := by
      exact_mod_cast tB
    unfold Totals.takeB
    nlinarith


/-! ## MeanHigh -/

theorem meanBounds_high_single (reg : D.Regular) (hh : D.Distinct) (Z : D.Family)
    (w : OwnerPlan Z) {j : J} (q : D.SinglePair j) (hpc : ¬ D.pairedChild j)
    {q' : D.SinglePair q.i} (hZ : Z q.i = .single q') {m : ℕ} (top : D.Top m (D.mark q.k))
    (hml : m < D.ht q.i) (hk : m < D.ht q'.k)
    (hα : (w.numbers j).α ≤ 64) (hβ : (w.numbers j).β ≤ 56) (b C : Bool)
    (h7 : D.mark q.k = D.value q'.i q'.b + D.mark q'.i + D.mark q'.k →
      (w.numbers j).takeC ≤
          D.stageMean j b C (!C)
            (panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b)) ∧
        (w.numbers j).takeB ≤
          D.stageMean j b C false
            (panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b))) :
    (w.numbers j).takeC ≤
        D.stageMean j b C (!C)
          (panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b)) ∧
      (w.numbers j).takeB ≤
        D.stageMean j b C false
          (panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b)) := by
  by_cases hspan : ∀ u : Fin 4 → F, combination (D.pairRows q'.i q'.k q'.b q'.c) u ≠ D.mark q.k
  · exact meanBounds_mid_span reg hh Z w q hpc hZ top hml hspan hα hβ b C
  · push Not at hspan
    obtain ⟨u, hu⟩ := hspan
    rcases span_cases_high hh q q' top hk u hu with h | h | h
    · exact meanBounds_span_restricted reg hh Z w q hpc hZ (Or.inl h) hα hβ b C
    · exact meanBounds_span_restricted reg hh Z w q hpc hZ (Or.inr h) hα hβ b C
    · exact h7 h

theorem meanBounds_high_single_full (reg : D.Regular) (hh : D.Distinct) (Z : D.Family)
    (w : OwnerPlan Z) (hw : NeedsReadable w) (hfr : FullRegimeNeed w) {j : J}
    (q : D.SinglePair j) (hpc : ¬ D.pairedChild j) {q' : D.SinglePair q.i}
    (hZ : Z q.i = .single q') {M : J} (top : D.Top (D.ht M) (D.mark q.k))
    (h0 : number (Z q.k).code = 0) (hml : D.ht M < D.ht q.i) (hk : D.ht M < D.ht q'.k)
    (hα : (w.numbers j).α ≤ 64) (hβ : (w.numbers j).β ≤ 56) (b C : Bool) :
    (w.numbers j).takeC ≤
        D.stageMean j b C (!C)
          (panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b)) ∧
      (w.numbers j).takeB ≤
        D.stageMean j b C false
          (panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b)) := by
  have ta : D.Top (D.ht q'.k) (D.mark q.i) := by
    have e := q'.pair
    rw [add_comm] at e
    exact D.repr_top q'.c q'.b q'.earlier e
  exact meanBounds_high_single reg hh Z w q hpc hZ top hml hk hα hβ b C (fun _ =>
    meanBounds_upper_full reg hh Z w hw hfr q hpc top h0 hml ta hk hα (by linarith) b C)


/-! ## UnmarkedCover -/

def UnmarkedNeed {Z : D.Family} (w : OwnerPlan Z) : Prop :=
  ∀ (k : J) (m : ℕ), number (Z k).code = 0 → D.Top m (D.mark k) → (∀ M : J, D.ht M ≠ m) →
    D.Readable (m + 1) (w.zeroNeed k)

theorem upper_fee_facts (reg : D.Regular) (hh : D.Distinct) (Z : D.Family) (w : OwnerPlan Z)
    (hun : UnmarkedNeed w) {j : J} (q : D.SinglePair j) {m : ℕ} (top : D.Top m (D.mark q.k))
    (hum : ∀ M : J, D.ht M ≠ m) (h0 : number (Z q.k).code = 0) (hkm : m < D.ht q.k)
    (C' : Bool) :
    D.Readable (m + 1) (fun x s => ind (x (D.mark q.k) = 0) *
        D.extendFee q.k q.c C' (w.zeroNeed q.k) (fun _ _ => 1) (1/2) x s) ∧
      8 * D.mean (fun x s => ind (x (D.mark q.k) = 0) *
          D.extendFee q.k q.c C' (w.zeroNeed q.k) (fun _ _ => 1) (1/2) x s) *
        D.mean (fun x s => upperHigh q C' (observe ![D.value q.k q.c] x) (s ∘ ![q.k])) = 1/2 ∧
      8 * D.mean (fun x (_ : J → Bool) => ind (x (D.mark q.k) = 0)) *
        D.mean (fun x s => upperHigh q C' (observe ![D.value q.k q.c] x) (s ∘ ![q.k])) = 1 ∧
      (∀ x s, D.extendFee q.k q.c C' (w.zeroNeed q.k) (fun _ _ => 1) (1/2) x s ≤ 1) := by
  obtain ⟨no, hp⟩ := code_zero_empty h0
  have rN : D.Readable (m + 1) (w.zeroNeed q.k) := hun q.k m h0 top hum
  have rI : D.Readable (m + 1) (fun x (_ : J → Bool) => ind (x (D.mark q.k) = 0)) :=
    (Readable.mask top.1).comp (fun v => ind (v = 0))
  have rE := readable_extendFee q.k q.c C' (1/2) rN (Readable.const (n := m + 1) (1:ℝ))
  have rF : D.Readable (m + 1) (fun x s => ind (x (D.mark q.k) = 0) *
      D.extendFee q.k q.c C' (w.zeroNeed q.k) (fun _ _ => 1) (1/2) x s) :=
    Readable.of_eq (rI.comp₂ rE (fun a c => a * c)) (fun _ _ => rfl)
  have hr1 : D.HighRows (m + 1) ![D.value q.k q.c] :=
    highRows1 (D.top q.k q.c) (by omega) (D.bound q.k)
  have inj1 : Function.Injective ![q.k] := fun a c _ => Subsingleton.elim a c
  have hj1 : ∀ u, m + 1 ≤ D.ht (![q.k] u) := by
    intro u
    fin_cases u
    simp only [Matrix.cons_val_fin_one]
    omega
  have lo := w.zeroBudget q.k no hp q.c C'
  have one := stage_one reg hh (Z q.k) q.c C'
  have hi : (1/2 : ℝ) ≤ D.stageMean q.k q.c C' false (fun _ _ => 1) := by rw [one]; norm_num
  have mean := D.extend_mean lo hi
  refine ⟨rF, ?_, ?_, fun x s => (D.extend_bounds (fun x s => (w.zeroRange q.k x s).2) lo hi x s).2⟩
  · unfold stageMean at mean
    rw [show (fun x s => D.stage q.k q.c C' false x s *
        D.extendFee q.k q.c C' (w.zeroNeed q.k) (fun _ _ => 1) (1/2) x s) =
        (fun x s => (ind (x (D.mark q.k) = 0) *
          D.extendFee q.k q.c C' (w.zeroNeed q.k) (fun _ _ => 1) (1/2) x s) *
          upperHigh q C' (observe ![D.value q.k q.c] x) (s ∘ ![q.k]))
        from funext fun x => funext fun s => by rw [stage_upper_split]; ring] at mean
    rw [D.mean_mul_readable rF hr1 ![q.k] inj1 hj1 (upperHigh q C')] at mean
    linarith
  · unfold stageMean at one
    simp only [mul_one] at one
    rw [show (fun x s => D.stage q.k q.c C' false x s) =
        (fun x s => ind (x (D.mark q.k) = 0) * upperHigh q C' (observe ![D.value q.k q.c] x) (s ∘ ![q.k]))
        from funext fun x => funext fun s => stage_upper_split q C' x s] at one
    rw [D.mean_mul_readable rI hr1 ![q.k] inj1 hj1 (upperHigh q C')] at one
    linarith

theorem meanBounds_upper_unmarked (reg : D.Regular) (hh : D.Distinct) (Z : D.Family)
    (w : OwnerPlan Z) (hw : NeedsReadable w) (hun : UnmarkedNeed w) {j : J}
    (q : D.SinglePair j) (hpc : ¬ D.pairedChild j) {m : ℕ} (top : D.Top m (D.mark q.k))
    (hum : ∀ M : J, D.ht M ≠ m) (h0 : number (Z q.k).code = 0)
    (hml : m < D.ht q.i) {T : ℕ} (ta : D.Top T (D.mark q.i)) (hT : m < T)
    (hα : (w.numbers j).α ≤ 192) (hβ : (w.numbers j).β ≤ 128) (b C : Bool) :
    (w.numbers j).takeC ≤
        D.stageMean j b C (!C)
          (panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b)) ∧
      (w.numbers j).takeB ≤
        D.stageMean j b C false
          (panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b)) := by
  have e3 : D.ht q.i < D.ht q.k := q.earlier
  have e4 : D.ht q.k < D.ht j := q.below
  have hTl : T < D.ht q.i := D.lower_top ta (D.mark_lower q.i)
  have hr4 : D.HighRows (m + 1) ![D.mark q.i, D.value q.i q.b, D.value q.k q.c, D.value j b] :=
    highRows4 ta (D.top q.i q.b) (D.top q.k q.c) (D.top j b) hTl e3 e4 (D.bound j) (by omega)
  have inj3 := inj_kji3 q
  have hj3 : ∀ u, m + 1 ≤ D.ht (![q.k, j, q.i] u) := by
    intro u
    fin_cases u <;> simp <;> omega
  have rI : D.Readable (m + 1) (fun x (_ : J → Bool) => ind (x (D.mark q.k) = 0)) :=
    (Readable.mask top.1).comp (fun v => ind (v = 0))
  -- the excess dominates the event times the fee, on both panels
  have point : ∀ (k : ℕ) (C' : Bool), (k = 55 ∧ C' = true) ∨ (k = 33 ∧ C' = false) → ∀ x s,
      (Profile.single q).event k x s *
          D.extendFee q.k q.c C' (w.zeroNeed q.k) (fun _ _ => 1) (1/2) x s ≤
        panelExcess (Profile.single q) k (w.src j q.k q.c) (w.src j q.i q.b) x s := by
    intro k C' hk x s
    unfold panelExcess clipSum
    by_cases he : ((Profile.single q).item x s).key = k
    · have ev : (Profile.single q).event k x s = 1 := ite_eq_left_of_eq_true 1 0 (eq_true he)
      rw [ev, one_mul, one_mul]
      have st : x (D.mark q.k) = 0 ∧ decide (x (D.value q.k q.c) = 0) = C' ∧ s q.k ≠ q.c := by
        rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · obtain ⟨_, h2⟩ := (key55_iff q x s).mp he
          obtain ⟨a1, a2, a3⟩ := symbol_five.mp h2
          exact ⟨a1, by simp [a2], a3⟩
        · obtain ⟨_, h2⟩ := (key33_iff q x s).mp he
          obtain ⟨a1, a2, a3⟩ := symbol_three.mp h2
          exact ⟨a1, by simp [a2], a3⟩
      have hsrc := src_ge_fee_zero reg hh Z w hw (l := j) (i := q.k) q.c C' e4 h0 st.1 st.2.1 st.2.2
      have hle := (upper_fee_facts reg hh Z w hun q top hum h0 (by omega) C').2.2.2 x s
      have r1 := (w.src_range j q.i q.b x s).1
      exact le_min hle (by linarith)
    · have ev : (Profile.single q).event k x s = 0 := ite_eq_right_of_eq_false 1 0 (eq_false he)
      rw [ev, zero_mul, zero_mul]
  constructor
  · obtain ⟨rF, hFH, hIH, -⟩ := upper_fee_facts reg hh Z w hun q top hum h0 (by omega) true
    refine le_trans ?_ (D.stage_mono j b C (!C) (point 55 true (Or.inl ⟨rfl, rfl⟩)))
    have hmean : D.stageMean j b C (!C) (fun x s => (Profile.single q).event 55 x s *
        D.extendFee q.k q.c true (w.zeroNeed q.k) (fun _ _ => 1) (1/2) x s) =
        8 * (D.mean (fun x s => ind (x (D.mark q.k) = 0) *
            D.extendFee q.k q.c true (w.zeroNeed q.k) (fun _ _ => 1) (1/2) x s) *
          D.mean (fun x s => jcHigh q b C (observe ![D.mark q.i, D.value q.i q.b, D.value q.k q.c,
            D.value j b] x) (s ∘ ![q.k, j, q.i]))) := by
      unfold stageMean
      rw [show (fun x s => D.stage j b C (!C) x s * ((Profile.single q).event 55 x s *
          D.extendFee q.k q.c true (w.zeroNeed q.k) (fun _ _ => 1) (1/2) x s)) =
          (fun x s => (ind (x (D.mark q.k) = 0) *
            D.extendFee q.k q.c true (w.zeroNeed q.k) (fun _ _ => 1) (1/2) x s) *
            jcHigh q b C (observe ![D.mark q.i, D.value q.i q.b, D.value q.k q.c, D.value j b] x)
              (s ∘ ![q.k, j, q.i]))
          from funext fun x => funext fun s => by
            rw [← mul_assoc, stage_e55_high q (Z q.i) b C x s]
            ring]
      rw [D.mean_mul_readable rF hr4 ![q.k, j, q.i] inj3 hj3 (jcHigh q b C)]
    have hIG : 8 * D.mean (fun x (_ : J → Bool) => ind (x (D.mark q.k) = 0)) *
        D.mean (fun x s => jcHigh q b C (observe ![D.mark q.i, D.value q.i q.b, D.value q.k q.c,
          D.value j b] x) (s ∘ ![q.k, j, q.i])) = 1/32 := by
      have freq := (Profile.single q).type1_freq reg hh (code_single q hpc) b C (!C) 55 (by decide)
      unfold stageMean at freq
      rw [show (fun x s => D.stage j b C (!C) x s * (Profile.single q).event 55 x s) =
          (fun x s => ind (x (D.mark q.k) = 0) *
            jcHigh q b C (observe ![D.mark q.i, D.value q.i q.b, D.value q.k q.c, D.value j b] x)
              (s ∘ ![q.k, j, q.i]))
          from funext fun x => funext fun s => stage_e55_high q (Z q.i) b C x s] at freq
      rw [D.mean_mul_readable rI hr4 ![q.k, j, q.i] inj3 hj3 (jcHigh q b C)] at freq
      linarith
    rw [hmean]
    set Fm := D.mean (fun x s => ind (x (D.mark q.k) = 0) *
        D.extendFee q.k q.c true (w.zeroNeed q.k) (fun _ _ => 1) (1/2) x s)
    set Hm := D.mean (fun x s => upperHigh q true (observe ![D.value q.k q.c] x) (s ∘ ![q.k]))
    set Im := D.mean (fun x (_ : J → Bool) => ind (x (D.mark q.k) = 0))
    set Gm := D.mean (fun x s => jcHigh q b C (observe ![D.mark q.i, D.value q.i q.b, D.value q.k q.c,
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
  · obtain ⟨rF, hFH, hIH, -⟩ := upper_fee_facts reg hh Z w hun q top hum h0 (by omega) false
    refine le_trans ?_ (D.stage_mono j b C false (point 33 false (Or.inr ⟨rfl, rfl⟩)))
    have hmean : D.stageMean j b C false (fun x s => (Profile.single q).event 33 x s *
        D.extendFee q.k q.c false (w.zeroNeed q.k) (fun _ _ => 1) (1/2) x s) =
        8 * (D.mean (fun x s => ind (x (D.mark q.k) = 0) *
            D.extendFee q.k q.c false (w.zeroNeed q.k) (fun _ _ => 1) (1/2) x s) *
          D.mean (fun x s => jbHigh q b C (observe ![D.mark q.i, D.value q.i q.b, D.value q.k q.c,
            D.value j b] x) (s ∘ ![q.k, j, q.i]))) := by
      unfold stageMean
      rw [show (fun x s => D.stage j b C false x s * ((Profile.single q).event 33 x s *
          D.extendFee q.k q.c false (w.zeroNeed q.k) (fun _ _ => 1) (1/2) x s)) =
          (fun x s => (ind (x (D.mark q.k) = 0) *
            D.extendFee q.k q.c false (w.zeroNeed q.k) (fun _ _ => 1) (1/2) x s) *
            jbHigh q b C (observe ![D.mark q.i, D.value q.i q.b, D.value q.k q.c, D.value j b] x)
              (s ∘ ![q.k, j, q.i]))
          from funext fun x => funext fun s => by
            rw [← mul_assoc, stage_e33_high q (Z q.i) b C x s]
            ring]
      rw [D.mean_mul_readable rF hr4 ![q.k, j, q.i] inj3 hj3 (jbHigh q b C)]
    have hIG : 8 * D.mean (fun x (_ : J → Bool) => ind (x (D.mark q.k) = 0)) *
        D.mean (fun x s => jbHigh q b C (observe ![D.mark q.i, D.value q.i q.b, D.value q.k q.c,
          D.value j b] x) (s ∘ ![q.k, j, q.i])) = 1/32 := by
      have freq := (Profile.single q).type1_freq reg hh (code_single q hpc) b C false 33 (by decide)
      unfold stageMean at freq
      rw [show (fun x s => D.stage j b C false x s * (Profile.single q).event 33 x s) =
          (fun x s => ind (x (D.mark q.k) = 0) *
            jbHigh q b C (observe ![D.mark q.i, D.value q.i q.b, D.value q.k q.c, D.value j b] x)
              (s ∘ ![q.k, j, q.i]))
          from funext fun x => funext fun s => stage_e33_high q (Z q.i) b C x s] at freq
      rw [D.mean_mul_readable rI hr4 ![q.k, j, q.i] inj3 hj3 (jbHigh q b C)] at freq
      linarith
    rw [hmean]
    set Fm := D.mean (fun x s => ind (x (D.mark q.k) = 0) *
        D.extendFee q.k q.c false (w.zeroNeed q.k) (fun _ _ => 1) (1/2) x s)
    set Hm := D.mean (fun x s => upperHigh q false (observe ![D.value q.k q.c] x) (s ∘ ![q.k]))
    set Im := D.mean (fun x (_ : J → Bool) => ind (x (D.mark q.k) = 0))
    set Gm := D.mean (fun x s => jbHigh q b C (observe ![D.mark q.i, D.value q.i q.b, D.value q.k q.c,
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


/-! ## MeanHighAll -/

theorem meanBounds_high_single_zero (reg : D.Regular) (hh : D.Distinct) (Z : D.Family)
    (w : OwnerPlan Z) (hw : NeedsReadable w) (hfr : FullRegimeNeed w) (hun : UnmarkedNeed w)
    {j : J} (q : D.SinglePair j) (hpc : ¬ D.pairedChild j) {q' : D.SinglePair q.i}
    (hZ : Z q.i = .single q') {m : ℕ} (top : D.Top m (D.mark q.k))
    (h0 : number (Z q.k).code = 0) (hml : m < D.ht q.i) (hk : m < D.ht q'.k)
    (hα : (w.numbers j).α ≤ 64) (hβ : (w.numbers j).β ≤ 56) (b C : Bool) :
    (w.numbers j).takeC ≤
        D.stageMean j b C (!C)
          (panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b)) ∧
      (w.numbers j).takeB ≤
        D.stageMean j b C false
          (panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b)) := by
  have ta : D.Top (D.ht q'.k) (D.mark q.i) := by
    have e := q'.pair
    rw [add_comm] at e
    exact D.repr_top q'.c q'.b q'.earlier e
  refine meanBounds_high_single reg hh Z w q hpc hZ top hml hk hα hβ b C (fun _ => ?_)
  by_cases hm : ∃ M : J, D.ht M = m
  · obtain ⟨M, hM⟩ := hm
    subst hM
    exact meanBounds_upper_full reg hh Z w hw hfr q hpc top h0 hml ta hk hα (by linarith) b C
  · push Not at hm
    exact meanBounds_upper_unmarked reg hh Z w hw hun q hpc top hm h0 hml ta hk
      (by linarith) (by linarith) b C


/-! ## MeanMidDouble -/

theorem meanBounds_mid_span_double (reg : D.Regular) (hh : D.Distinct) (Z : D.Family)
    (w : OwnerPlan Z) {j : J} (q : D.SinglePair j) (hpc : ¬ D.pairedChild j) {P : D.Doubled q.i}
    (hZ : Z q.i = .double P) {m : ℕ} (top : D.Top m (D.mark q.k)) (hml : m < D.ht q.i)
    (hspan : ∀ u : Option (Fin 4) → F,
      combination (D.singleRows P.i P.k P.l P.d P.b P.c) u ≠ D.mark q.k)
    (hα : (w.numbers j).α ≤ 128) (hβ : (w.numbers j).β ≤ 56) (b C : Bool) :
    (w.numbers j).takeC ≤
        D.stageMean j b C (!C)
          (panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b)) ∧
      (w.numbers j).takeB ≤
        D.stageMean j b C false
          (panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b)) := by
  have k1 : D.ht P.k < D.ht P.i := P.lt
  have k2 : D.ht P.l < D.ht P.i := P.lt'
  have k3 : D.ht P.i < D.ht q.i := P.top
  have plow : ∀ t, D.Below (D.ht q.i) (D.singleRows P.i P.k P.l P.d P.b P.c t) := by
    intro t
    rcases t with _ | t
    · exact below_of_top_lt (D.top P.i P.d) k3
    · exact D.pair_lower P.b P.c (by omega) (by omega) t
  have fr : D.Fresh (Sum.elim (freeDoubleAt hh hZ).rows
      ![D.mark q.k, D.value q.k q.c, D.value j b]) :=
    fresh_adjoin_not_span q (D.single_fresh hh P.ne P.lt P.lt' P.d P.b P.c) plow
      (D.top q.i P.zero) top hml hspan b
  have h300 : 300 ≤ number (Z q.i).code := by rw [hZ]; exact code_double P
  have hcode : number (Z q.i).code ≠ 0 := by omega
  have hfl : ∀ x s, x (D.mark q.i) = 0 → s q.i ≠ q.b →
      ¬ (number (Z q.i).code = 100 ∧ ((Z q.i).item x s).key = 33) → 0 ≤ w.floor q.i q.b x s :=
    fun x s _ _ h33 => w.floor_nonneg q.i q.b x s h33
  have hC := meanC_rows_free reg hh Z w q hpc (freeDoubleAt hh hZ) hcode b C fr hfl
  have hB := meanB_rows_free reg hh Z w q hpc (freeDoubleAt hh hZ) hcode b C fr hfl
  have hl : lowC (Z q.i).code = 3/8 := by
    unfold lowC
    rw [ite_eq_right (by omega)]
  rw [hl] at hC
  constructor
  · unfold Totals.takeC
    linarith
  · unfold Totals.takeB
    linarith

end Reservations.Selection.System.Transfer
#print axioms Reservations.Selection.System.Transfer.meanBounds_mid_span_double
