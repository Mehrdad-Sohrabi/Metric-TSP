import Reservations.GapNormal7
import Reservations.FullRegimeCover

/-!
# The span cases `h_i = c1 + h_c2` and `h_i = h_c1 + h_c2` (Draft 7598–7601, 7629–7630)

Notation of `GapNormal7`: single lower donor `q'` at `q.i` (`h_a = c1 + c2`, raw panel bits
`z = [c1]`, `g = [h_c1]`, `d = [h_c2]`). When the upper mark is `c1 + h_c2` or `h_c1 + h_c2`, the
condition `[h_i] = 0` of `J_C`, `J_B` is the homogeneous test `z + d` even, respectively `g + d`
even, on the lower donor's raw bits (`mark_zero_iff_test`). The lower panel is then restricted by
that one equation and stays independent of the remaining owner rows (`p`, the owner's slot), which
have private tops above `l` (`fresh_add2`). Through `rawLink_samples` its mean is the filtered
sample sum, checked in the kernel (`spanOK_all`):
`E(S | J_C) ≥ 1/4` and `E(S | J_B) ≥ 7/32` at layouts `100` and `200`
(`meanBounds_span_restricted`: both `MeanBounds` fields for `α ≤ 64`, `β ≤ 56`).

The third span form `c1 + h_c1 + h_c2` (normal `(1,1,1)`) leaves the lower donor only `1/8`
(`lower100_normal7`) and is covered by the upper donor (`meanBounds_upper_full` at type zero with a
marked top).
-/

noncomputable section
namespace Reservations.Selection
open Finset Parity Signed Signed.Table LocalBits
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

/-- `z + d` even (normal `(1,0,1)`). -/
def evenZD (c : ℕ) : Bool := (c % 2 + c / 4 % 2) % 2 == 0

/-- `g + d` even (normal `(0,1,1)`). -/
def evenGD (c : ℕ) : Bool := (c / 2 % 2 + c / 4 % 2) % 2 == 0

/-- The filtered sample sums reach the threshold at both orientations, on 16 of 32 entries. -/
def spanOK (L : Layout) (T : ℕ → Bool) (st : ℕ) (thr : Int) : Bool :=
  [false, true].all fun t =>
    decide (thr ≤ DonorPanels.total ((sampleS L st t).filter (fun e => T e.1))
      (fun e => DonorPanels.clip e.2.2)) &&
    ((sampleS L st t).filter (fun e => T e.1)).length == 16

theorem spanOK_all :
    spanOK .l100 evenZD 2 200000000000 = true ∧ spanOK .l100 evenGD 2 200000000000 = true ∧
    spanOK .l100 evenZD 1 175000000000 = true ∧ spanOK .l100 evenGD 1 175000000000 = true ∧
    spanOK .l200 evenZD 2 200000000000 = true ∧ spanOK .l200 evenGD 2 200000000000 = true ∧
    spanOK .l200 evenZD 1 175000000000 = true ∧ spanOK .l200 evenGD 1 175000000000 = true := by
  decide +kernel

theorem evenZD_iff : ∀ a g d : F, evenZD (a.val + 2 * g.val + 4 * d.val) = true ↔ a + d = 0 := by
  decide

theorem evenGD_iff : ∀ a g d : F, evenGD (a.val + 2 * g.val + 4 * d.val) = true ↔ g + d = 0 := by
  decide

namespace System
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}

/-- Two rows with successive private tops above a fresh family extend it. -/
theorem fresh_add2 {R₁ : Type} [Fintype R₁] {r₁ : R₁ → A} (h : D.Fresh r₁) {a₁ a₂ : A}
    {k₁ k₂ : ℕ} (t₁ : D.Top k₁ a₁) (t₂ : D.Top k₂ a₂) (h12 : k₁ < k₂) (n₂ : k₂ < D.n)
    (b₁ : ∀ i, D.Below k₁ (r₁ i)) :
    D.Fresh (Sum.elim r₁ ![a₁, a₂]) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro u hu
    change (∑ i, u i • Sum.elim r₁ ![a₁, a₂] i) = 0 at hu
    rw [Fintype.sum_sum_type, Fin.sum_univ_two] at hu
    simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one] at hu
    have e2 : u (Sum.inr 1) = 0 := by
      have e := congrArg (D.test k₂) hu
      simp [map_sum, map_smul, map_add, t₂.2, t₁.1 _ h12, fun i => b₁ i _ h12.le] at e
      exact e
    rw [e2, zero_smul, add_zero] at hu
    have e1 : u (Sum.inr 0) = 0 := by
      have e := congrArg (D.test k₁) hu
      simp [map_sum, map_smul, map_add, t₁.2, fun i => b₁ i _ le_rfl] at e
      exact e
    rw [e1, zero_smul, add_zero] at hu
    have hl : (fun i => u (Sum.inl i)) = 0 := h.inj (hu.trans (map_zero _).symm)
    funext i
    rcases i with i | i
    · exact congrFun hl i
    · fin_cases i
      · exact e1
      · exact e2
  · rintro (i | i)
    · exact h.bounded i
    · fin_cases i
      · exact below_of_top_lt t₁ (by omega)
      · exact below_of_top_lt t₂ n₂

/-- The raw bits of a single readout's rows, as values. -/
theorem rawBitsS_observe {i : J} (q' : D.SinglePair i) (x : Mask A) :
    rawBitsS (observe (D.singleRows i q'.i q'.k q'.zero q'.b q'.c) x) =
      (x (D.value q'.i q'.b)).val + 2 * (x (D.mark q'.i)).val + 4 * (x (D.mark q'.k)).val := rfl

/-- The two restricted span forms as tests on the lower raw bits. -/
def spanTest {i : J} (q' : D.SinglePair i) (k : J) : ℕ → Bool :=
  if D.mark k = D.value q'.i q'.b + D.mark q'.k then evenZD else evenGD

theorem mark_zero_iff_test {i : J} (q' : D.SinglePair i) (k : J)
    (hform : D.mark k = D.value q'.i q'.b + D.mark q'.k ∨ D.mark k = D.mark q'.i + D.mark q'.k)
    (x : Mask A) :
    x (D.mark k) = 0 ↔
      spanTest q' k (rawBitsS (observe (D.singleRows i q'.i q'.k q'.zero q'.b q'.c) x)) = true := by
  rw [rawBitsS_observe]
  unfold spanTest
  split_ifs with h5
  · rw [evenZD_iff, h5, map_add]
  · have h6 : D.mark k = D.mark q'.i + D.mark q'.k := hform.resolve_left h5
    rw [evenGD_iff, h6, map_add]

variable [Fintype J]

/-- `J_C` with the upper mark condition moved to the lower raw bits. -/
def ownerC2 {j : J} (q : D.SinglePair j) (b C : Bool) (w : Fin 2 → F) (t : Fin 2 → Bool) : ℝ :=
  ind (w 0 = 0 ∧ decide (t 0 = q.c) = false ∧ decide (w 1 = 0) = C ∧ decide (t 1 = b) = !C)

/-- `J_B` with the upper mark condition moved to the lower raw bits. -/
def ownerB2 {j : J} (q : D.SinglePair j) (b C : Bool) (w : Fin 2 → F) (t : Fin 2 → Bool) : ℝ :=
  ind (w 0 = 1 ∧ decide (t 0 = q.c) = false ∧ decide (w 1 = 0) = C ∧ decide (t 1 = b) = false)

/-- The lower part: own datum, the span test on the raw bits, and a readout function. -/
def lowerT {i : J} (q' : D.SinglePair i) (u : Data) (T : ℕ → Bool) (g : Readout → ℝ)
    (w : Option (Fin 4) → F) (t : Fin 3 → Bool) : ℝ :=
  let o := singleRead w (fun v => decide (t v = ![q'.zero, q'.b, q'.c] v))
  if (encode o).1 = u ∧ T (rawBitsS w) = true then g o else 0

theorem lowerT_observe {i : J} (q' : D.SinglePair i) (u : Data) (T : ℕ → Bool) (g : Readout → ℝ)
    (x : Mask A) (s : J → Bool) :
    lowerT q' u T g (observe (D.singleRows i q'.i q'.k q'.zero q'.b q'.c) x) (s ∘ ![i, q'.i, q'.k]) =
      if (Profile.single q').addr x s = u ∧
          T (rawBitsS (observe (D.singleRows i q'.i q'.k q'.zero q'.b q'.c) x)) = true
        then g ((Profile.single q').read x s) else 0 := by
  unfold lowerT Profile.addr
  rw [read_single_observe]

theorem ind_mul_ind (P Q : Prop) : ind P * ind Q = ind (P ∧ Q) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [ind, hP, hQ]

theorem ind_iff {P Q : Prop} (h : P ↔ Q) : ind P = ind Q := by rw [propext h]

theorem ite_ind (P : Prop) [Decidable P] (a : ℝ) : (if P then a else 0) = ind P * a := by
  by_cases hP : P <;> simp [ind, hP]

/-- The factorization of the stage times `J_C` times a lower function, in the span case. -/
theorem stage_e55_span {j : J} (q : D.SinglePair j) (q' : D.SinglePair q.i)
    (hform : D.mark q.k = D.value q'.i q'.b + D.mark q'.k ∨ D.mark q.k = D.mark q'.i + D.mark q'.k)
    (b C : Bool) (g : Readout → ℝ) (x : Mask A) (s : J → Bool) :
    D.stage j b C (!C) x s * ((Profile.single q).event 55 x s * g ((Profile.single q').read x s)) =
      lowerT q' ((0:F), (0:F), (Profile.single q').zero != q.b) (spanTest q' q.k) g
          (observe (D.singleRows q.i q'.i q'.k q'.zero q'.b q'.c) x) (s ∘ ![q.i, q'.i, q'.k]) *
        ownerC2 q b C (observe ![D.value q.k q.c, D.value j b] x) (s ∘ ![q.k, j]) := by
  rw [stage_e55_gen q (Profile.single q') b C (fun x s => g ((Profile.single q').read x s)) x s,
    lowerT_observe, ite_ind, ite_ind]
  have hT := mark_zero_iff_test q' q.k hform x
  have h5 : D.symbol x s q.k q.c = 5 ↔
      x (D.mark q.k) = 0 ∧ x (D.value q.k q.c) = 0 ∧ s q.k ≠ q.c := symbol_five
  unfold ownerPart ownerC2
  have key : ind (decide (x (D.value j b) = 0) = C ∧ decide (s j = b) = !C ∧
        D.symbol x s q.k q.c = 5) *
      ind ((Profile.single q').addr x s = ((0:F), (0:F), (Profile.single q').zero != q.b)) =
      ind ((Profile.single q').addr x s = ((0:F), (0:F), (Profile.single q').zero != q.b) ∧
          spanTest q' q.k (rawBitsS (observe (D.singleRows q.i q'.i q'.k q'.zero q'.b q'.c) x)) =
            true) *
        ind (observe ![D.value q.k q.c, D.value j b] x 0 = 0 ∧
          decide ((s ∘ ![q.k, j]) 0 = q.c) = false ∧
          decide (observe ![D.value q.k q.c, D.value j b] x 1 = 0) = C ∧
          decide ((s ∘ ![q.k, j]) 1 = b) = !C) := by
    rw [ind_mul_ind, ind_mul_ind]
    apply ind_iff
    rw [h5, ← hT]
    simp only [observe, Function.comp, Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · rintro ⟨⟨h1, h2, h3, h4, h6⟩, hQ⟩
      exact ⟨⟨hQ, h3⟩, h4, decide_eq_false h6, h1, h2⟩
    · rintro ⟨⟨hQ, h3⟩, h4, h6, h1, h2⟩
      exact ⟨⟨h1, h2, h3, h4, of_decide_eq_false h6⟩, hQ⟩
  calc _ = (ind (decide (x (D.value j b) = 0) = C ∧ decide (s j = b) = !C ∧
        D.symbol x s q.k q.c = 5) *
      ind ((Profile.single q').addr x s = ((0:F), (0:F), (Profile.single q').zero != q.b))) *
        g ((Profile.single q').read x s) := by ring
    _ = _ := by rw [key]; ring

/-- The factorization of the stage times `J_B` times a lower function, in the span case. -/
theorem stage_e33_span {j : J} (q : D.SinglePair j) (q' : D.SinglePair q.i)
    (hform : D.mark q.k = D.value q'.i q'.b + D.mark q'.k ∨ D.mark q.k = D.mark q'.i + D.mark q'.k)
    (b C : Bool) (g : Readout → ℝ) (x : Mask A) (s : J → Bool) :
    D.stage j b C false x s * ((Profile.single q).event 33 x s * g ((Profile.single q').read x s)) =
      lowerT q' ((1:F), (0:F), (Profile.single q').zero != q.b) (spanTest q' q.k) g
          (observe (D.singleRows q.i q'.i q'.k q'.zero q'.b q'.c) x) (s ∘ ![q.i, q'.i, q'.k]) *
        ownerB2 q b C (observe ![D.value q.k q.c, D.value j b] x) (s ∘ ![q.k, j]) := by
  rw [stage_e33_gen q (Profile.single q') b C (fun x s => g ((Profile.single q').read x s)) x s,
    lowerT_observe, ite_ind, ite_ind]
  have hT := mark_zero_iff_test q' q.k hform x
  have h3 : D.symbol x s q.k q.c = 3 ↔
      x (D.mark q.k) = 0 ∧ x (D.value q.k q.c) = 1 ∧ s q.k ≠ q.c := symbol_three
  unfold ownerPartB ownerB2
  have key : ind (decide (x (D.value j b) = 0) = C ∧ decide (s j = b) = false ∧
        D.symbol x s q.k q.c = 3) *
      ind ((Profile.single q').addr x s = ((1:F), (0:F), (Profile.single q').zero != q.b)) =
      ind ((Profile.single q').addr x s = ((1:F), (0:F), (Profile.single q').zero != q.b) ∧
          spanTest q' q.k (rawBitsS (observe (D.singleRows q.i q'.i q'.k q'.zero q'.b q'.c) x)) =
            true) *
        ind (observe ![D.value q.k q.c, D.value j b] x 0 = 1 ∧
          decide ((s ∘ ![q.k, j]) 0 = q.c) = false ∧
          decide (observe ![D.value q.k q.c, D.value j b] x 1 = 0) = C ∧
          decide ((s ∘ ![q.k, j]) 1 = b) = false) := by
    rw [ind_mul_ind, ind_mul_ind]
    apply ind_iff
    rw [h3, ← hT]
    simp only [observe, Function.comp, Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · rintro ⟨⟨h1, h2, h3, h4, h6⟩, hQ⟩
      exact ⟨⟨hQ, h3⟩, h4, decide_eq_false h6, h1, h2⟩
    · rintro ⟨⟨hQ, h3⟩, h4, h6, h1, h2⟩
      exact ⟨⟨h1, h2, h3, h4, of_decide_eq_false h6⟩, hQ⟩
  calc _ = (ind (decide (x (D.value j b) = 0) = C ∧ decide (s j = b) = false ∧
        D.symbol x s q.k q.c = 3) *
      ind ((Profile.single q').addr x s = ((1:F), (0:F), (Profile.single q').zero != q.b))) *
        g ((Profile.single q').read x s) := by ring
    _ = _ := by rw [key]; ring

theorem spanOK_get {L : Layout} {T : ℕ → Bool} {st : ℕ} {thr : Int}
    (h : spanOK L T st thr = true) (t : Bool) :
    thr ≤ DonorPanels.total ((sampleS L st t).filter (fun e => T e.1))
        (fun e => DonorPanels.clip e.2.2) ∧
      ((sampleS L st t).filter (fun e => T e.1)).length = 16 := by
  simp only [spanOK, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at h
  cases t
  · exact h.1
  · exact h.2

theorem code_single_cases {i : J} (q' : D.SinglePair i) :
    (Profile.single q').code = .l100 ∨ (Profile.single q').code = .l200 := by
  unfold Profile.code
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem spanTest_cases {i : J} (q' : D.SinglePair i) (k : J) :
    spanTest q' k = evenZD ∨ spanTest q' k = evenGD := by
  unfold spanTest
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The kernel thresholds for the two restricted span tests, at layouts `100` and `200`. -/
theorem span_thresholds {i : J} (q' : D.SinglePair i) (k : J) :
    spanOK (Profile.single q').code (spanTest q' k) 2 200000000000 = true ∧
      spanOK (Profile.single q').code (spanTest q' k) 1 175000000000 = true := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := spanOK_all
  rcases code_single_cases q' with h | h <;> rcases spanTest_cases q' k with g | g <;>
    rw [h, g] <;> simp_all

theorem activeDatum_two (t : Bool) : activeDatum 2 t = ((0:F), (0:F), t) := by
  simp [activeDatum]

theorem activeDatum_one (t : Bool) : activeDatum 1 t = ((1:F), (0:F), t) := by
  simp [activeDatum]

/-- The lower rows, the upper slot and the owner's slot are fresh. -/
theorem fresh_span_rows (hh : D.Distinct) {j : J} (q : D.SinglePair j) (q' : D.SinglePair q.i)
    (b : Bool) :
    D.Fresh (Sum.elim (D.singleRows q.i q'.i q'.k q'.zero q'.b q'.c)
      ![D.value q.k q.c, D.value j b]) := by
  have e3 : D.ht q.i < D.ht q.k := q.earlier
  have e4 : D.ht q.k < D.ht j := q.below
  exact D.fresh_add2 (freeSingle hh q').fresh (D.top q.k q.c) (D.top j b) e4 (D.bound j)
    ((freeSingle hh q').low _ e3)

/-- **Both mean bounds in the restricted span cases** `h_i = c1 + h_c2` and `h_i = h_c1 + h_c2`:
`E(S | J_C) ≥ 1/4` and `E(S | J_B) ≥ 7/32` from the lower donor restricted by one equation, for
`α ≤ 64`, `β ≤ 56`. -/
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

end System
end Reservations.Selection
