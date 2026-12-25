import Reservations.MeanHigh

/-!
# A type-zero upper donor at an unmarked top (Draft 6726–6738, 7585, 7629–7630)

At an unmarked top `m` the draft's type-zero need is the indicator of the union of the singleton
events assigned to the owner (Draft 6727–6730): it reads only rows of top at most `m` and coins
of owners below `m`, and involves no shares or neighbouring states. In Lean this is the plan
property `UnmarkedNeed`: the need is readable at `m + 1`.

For a type-one owner whose upper donor has type zero with an unmarked top `m`, with `m < l` and
`top(h_a) > m`, the rows of `J_C` other than `h_i` have private tops above `m`, so by
`mean_mul_readable` they are independent of the upper donor's source, which is at least its
interpolated fee (`src_ge_fee_zero`). The fee has stage mean exactly `1/2` (`extend_mean`). Hence
`E(S | J_C) ≥ 1/2` and `E(S | J_B) ≥ 1/2` (`meanBounds_upper_unmarked`): both `MeanBounds` fields
for `α ≤ 192`, `β ≤ 128`. The probability of the upper donor's own high conditions cancels between
the three identities used (`extend_mean`, `stage_one`, `type1_freq`).
-/

noncomputable section
namespace Reservations.Selection.System
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}

theorem highRows1 {a : A} {k L : ℕ} (t : D.Top k a) (hL : L ≤ k) (hn : k < D.n) :
    D.HighRows L ![a] := by
  intro u hu
  have h0 : u 0 = 1 := by
    rcases binary (u 0) with h | h
    · exfalso
      apply hu
      funext i
      fin_cases i
      exact h
    · exact h
  refine ⟨k, hL, hn, ?_⟩
  have hc : combination ![a] u = u 0 • a := by
    change (∑ i, u i • ![a] i) = _
    rw [Fin.sum_univ_one]
    rfl
  rw [hc, h0, one_smul]
  exact t

theorem highRows4 {a₀ a₁ a₂ a₃ : A} {k₀ k₁ k₂ k₃ L : ℕ} (t₀ : D.Top k₀ a₀) (t₁ : D.Top k₁ a₁)
    (t₂ : D.Top k₂ a₂) (t₃ : D.Top k₃ a₃) (h01 : k₀ < k₁) (h12 : k₁ < k₂) (h23 : k₂ < k₃)
    (hn : k₃ < D.n) (hL : L ≤ k₀) :
    D.HighRows L ![a₀, a₁, a₂, a₃] := by
  intro u hu
  have hc : combination ![a₀, a₁, a₂, a₃] u = (u 0 • a₀ + u 1 • a₁ + u 2 • a₂) + u 3 • a₃ := by
    change (∑ i, u i • ![a₀, a₁, a₂, a₃] i) = _
    rw [Fin.sum_univ_four]
    rfl
  rw [hc]
  rcases binary (u 3) with h3 | h3
  · rw [h3, zero_smul, add_zero]
    have hv : (![u 0, u 1, u 2] : Fin 3 → F) ≠ 0 := by
      intro hv
      apply hu
      funext i
      fin_cases i
      · exact congrFun hv 0
      · exact congrFun hv 1
      · exact congrFun hv 2
      · exact h3
    obtain ⟨T, h1, h2, h4⟩ := highRows3 t₀ t₁ t₂ h01 h12 (by omega) hL _ hv
    refine ⟨T, h1, h2, ?_⟩
    have hc3 : combination ![a₀, a₁, a₂] ![u 0, u 1, u 2] = u 0 • a₀ + u 1 • a₁ + u 2 • a₂ := by
      change (∑ i, ![u 0, u 1, u 2] i • ![a₀, a₁, a₂] i) = _
      rw [Fin.sum_univ_three]
      rfl
    rw [← hc3]
    exact h4
  · refine ⟨k₃, by omega, hn, ?_⟩
    rw [h3, one_smul]
    apply top_add_of_below t₃
    intro l hl
    have below (k : ℕ) (a : A) (t : D.Top k a) (c : F) (hk : k < k₃) : D.test l (c • a) = 0 := by
      rw [map_smul, t.1 l (by omega), smul_zero]
    rw [map_add, map_add, below k₀ a₀ t₀ _ (by omega), below k₁ a₁ t₁ _ (by omega),
      below k₂ a₂ t₂ _ (by omega), add_zero, add_zero]

variable [Fintype J]

/-- The concrete type-zero need at an unmarked top reads only through that top. -/
def UnmarkedNeed {Z : D.Family} (w : OwnerPlan Z) : Prop :=
  ∀ (k : J) (m : ℕ), number (Z k).code = 0 → D.Top m (D.mark k) → (∀ M : J, D.ht M ≠ m) →
    D.Readable (m + 1) (w.zeroNeed k)

/-- `J_C` without the upper mark, from the four high rows and three coins. -/
def jcHigh {j : J} (q : D.SinglePair j) (b C : Bool) (w : Fin 4 → F) (t : Fin 3 → Bool) : ℝ :=
  ind (w 0 = 0 ∧ w 1 = 0 ∧ decide (t 2 = q.b) = false ∧ w 2 = 0 ∧ decide (t 0 = q.c) = false ∧
    decide (w 3 = 0) = C ∧ decide (t 1 = b) = !C)

/-- `J_B` without the upper mark, from the four high rows and three coins. -/
def jbHigh {j : J} (q : D.SinglePair j) (b C : Bool) (w : Fin 4 → F) (t : Fin 3 → Bool) : ℝ :=
  ind (w 0 = 0 ∧ w 1 = 1 ∧ decide (t 2 = q.b) = false ∧ w 2 = 1 ∧ decide (t 0 = q.c) = false ∧
    decide (w 3 = 0) = C ∧ decide (t 1 = b) = false)

/-- The upper donor's own stage without its mark. -/
def upperHigh {j : J} (q : D.SinglePair j) (C' : Bool) (w : Fin 1 → F) (t : Fin 1 → Bool) : ℝ :=
  ind (decide (w 0 = 0) = C' ∧ decide (t 0 = q.c) = false)

theorem digit_five_iff (a h : F) (s : Bool) : digit a h s = 5 ↔ h = 0 ∧ a = 0 ∧ s = false :=
  digit_c00 a h s

theorem digit_three_iff (a h : F) (s : Bool) : digit a h s = 3 ↔ h = 0 ∧ a = 1 ∧ s = false :=
  digit_b10 a h s

theorem stage_e55_high {j : J} (q : D.SinglePair j) (p : D.Profile q.i) (b C : Bool) (x : Mask A)
    (s : J → Bool) :
    D.stage j b C (!C) x s * (Profile.single q).event 55 x s =
      ind (x (D.mark q.k) = 0) *
        jcHigh q b C (observe ![D.mark q.i, D.value q.i q.b, D.value q.k q.c, D.value j b] x)
          (s ∘ ![q.k, j, q.i]) := by
  rw [stage_e55_jc q p b C x s]
  unfold jcFun jcHigh
  rw [ind_mul_ind, ind_mul_ind]
  apply ind_iff
  simp only [observe, Function.comp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.tail_cons,
    Matrix.head_cons, digit_five_iff]
  tauto

theorem stage_e33_high {j : J} (q : D.SinglePair j) (p : D.Profile q.i) (b C : Bool) (x : Mask A)
    (s : J → Bool) :
    D.stage j b C false x s * (Profile.single q).event 33 x s =
      ind (x (D.mark q.k) = 0) *
        jbHigh q b C (observe ![D.mark q.i, D.value q.i q.b, D.value q.k q.c, D.value j b] x)
          (s ∘ ![q.k, j, q.i]) := by
  rw [stage_e33_jb q p b C x s]
  unfold jbFun jbHigh
  rw [ind_mul_ind, ind_mul_ind]
  apply ind_iff
  simp only [observe, Function.comp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.tail_cons,
    Matrix.head_cons, digit_three_iff]
  tauto

theorem stage_upper_split {j : J} (q : D.SinglePair j) (C' : Bool) (x : Mask A) (s : J → Bool) :
    D.stage q.k q.c C' false x s =
      ind (x (D.mark q.k) = 0) * upperHigh q C' (observe ![D.value q.k q.c] x) (s ∘ ![q.k]) := by
  unfold stage upperHigh
  rw [ind_mul_ind]
  apply ind_iff
  simp only [observe, Function.comp, Matrix.cons_val_fin_one]

theorem inj_kji3 {j : J} (q : D.SinglePair j) : Function.Injective ![q.k, j, q.i] := by
  have e3 : D.ht q.i < D.ht q.k := q.earlier
  have e4 : D.ht q.k < D.ht j := q.below
  intro a c hac
  have h := congrArg D.ht hac
  fin_cases a <;> fin_cases c <;> simp at h ⊢ <;> omega

/-- The upper donor's interpolated fee at its own stage `C'`: readable through `m`, stage mean
`1/2` split off the high conditions, the stage weight split likewise, and at most one. -/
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

/-- **Both mean bounds through a type-zero upper donor at an unmarked top**: with `m < l` and
`top(h_a) > m`, `E(S | J_C) ≥ 1/2` and `E(S | J_B) ≥ 1/2`, so both fields hold for `α ≤ 192`,
`β ≤ 128` (under `NeedsReadable` and the concrete-need property `UnmarkedNeed`). -/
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

end Reservations.Selection.System
