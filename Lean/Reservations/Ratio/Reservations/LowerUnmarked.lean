import Reservations.LowerZeroFull

/-!
# A type-zero lower donor at an unmarked top below `m` (`m < l`)

The mirror of `UnmarkedCover` for the lower donor. If the lower donor has type zero and its mark
`h_a` has an unmarked top `T < m`, its concrete need reads only through `T` (`UnmarkedNeed`). The
other rows of `J_C` — `h_i` (top `m > T`), the lower slot `a`, the upper slot `p`, the owner's slot —
have private tops above `T`, so the lower source's interpolated fee keeps its exact stage mean
`1/2`: `E(S | J_C), E(S | J_B) ≥ 1/2` (`meanBounds_lower_unmarked`, `α ≤ 192`, `β ≤ 128`), whatever
the upper donor.
-/

noncomputable section
namespace Reservations.Selection.System
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A} [Fintype J]

/-- `J_C` without the lower mark, from the four high rows and three coins. -/
def jcLow {j : J} (q : D.SinglePair j) (b C : Bool) (w : Fin 4 → F) (t : Fin 3 → Bool) : ℝ :=
  ind (w 0 = 0 ∧ w 1 = 0 ∧ decide (t 2 = q.b) = false ∧ w 2 = 0 ∧ decide (t 0 = q.c) = false ∧
    decide (w 3 = 0) = C ∧ decide (t 1 = b) = !C)

/-- `J_B` without the lower mark, from the four high rows and three coins. -/
def jbLow {j : J} (q : D.SinglePair j) (b C : Bool) (w : Fin 4 → F) (t : Fin 3 → Bool) : ℝ :=
  ind (w 0 = 0 ∧ w 1 = 1 ∧ decide (t 2 = q.b) = false ∧ w 2 = 1 ∧ decide (t 0 = q.c) = false ∧
    decide (w 3 = 0) = C ∧ decide (t 1 = b) = false)

/-- The lower donor's own stage without its mark. -/
def lowerHigh {j : J} (q : D.SinglePair j) (C' : Bool) (w : Fin 1 → F) (t : Fin 1 → Bool) : ℝ :=
  ind (decide (w 0 = 0) = C' ∧ decide (t 0 = q.b) = false)

theorem stage_e55_low {j : J} (q : D.SinglePair j) (p : D.Profile q.i) (b C : Bool) (x : Mask A)
    (s : J → Bool) :
    D.stage j b C (!C) x s * (Profile.single q).event 55 x s =
      ind (x (D.mark q.i) = 0) *
        jcLow q b C (observe ![D.mark q.k, D.value q.i q.b, D.value q.k q.c, D.value j b] x)
          (s ∘ ![q.k, j, q.i]) := by
  rw [stage_e55_jc q p b C x s]
  unfold jcFun jcLow
  rw [ind_mul_ind, ind_mul_ind]
  apply ind_iff
  simp only [observe, Function.comp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.tail_cons,
    Matrix.head_cons, digit_five_iff]
  tauto

theorem stage_e33_low {j : J} (q : D.SinglePair j) (p : D.Profile q.i) (b C : Bool) (x : Mask A)
    (s : J → Bool) :
    D.stage j b C false x s * (Profile.single q).event 33 x s =
      ind (x (D.mark q.i) = 0) *
        jbLow q b C (observe ![D.mark q.k, D.value q.i q.b, D.value q.k q.c, D.value j b] x)
          (s ∘ ![q.k, j, q.i]) := by
  rw [stage_e33_jb q p b C x s]
  unfold jbFun jbLow
  rw [ind_mul_ind, ind_mul_ind]
  apply ind_iff
  simp only [observe, Function.comp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.tail_cons,
    Matrix.head_cons, digit_three_iff]
  tauto

theorem stage_lower_split {j : J} (q : D.SinglePair j) (C' : Bool) (x : Mask A) (s : J → Bool) :
    D.stage q.i q.b C' false x s =
      ind (x (D.mark q.i) = 0) * lowerHigh q C' (observe ![D.value q.i q.b] x) (s ∘ ![q.i]) := by
  unfold stage lowerHigh
  rw [ind_mul_ind]
  apply ind_iff
  simp only [observe, Function.comp, Matrix.cons_val_fin_one]

/-- The lower donor's interpolated fee at its own stage `C'`: readable through `T`, stage mean
`1/2` split off the high conditions, the stage weight split likewise, and at most one. -/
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

/-- **Both mean bounds through a type-zero lower donor at an unmarked top `T < m`** (`m < l`):
`E(S | J_C) ≥ 1/2` and `E(S | J_B) ≥ 1/2`, so both fields hold for `α ≤ 192`, `β ≤ 128` (under
`NeedsReadable` and `UnmarkedNeed`), whatever the upper donor. -/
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

end Reservations.Selection.System
