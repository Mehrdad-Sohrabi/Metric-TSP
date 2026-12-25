import Reservations.FullRegime
import Reservations.MeanLowerAll

/-!
# A type-zero upper donor pays through its full regime (Draft 6740–6759, 7629–7630)

At a type-zero owner `k` whose mark has its top at an owner `M` (a marked top), the draft's need is
`g_k = 1` on the full regime `[h_k] = [h_M] = [h_k + value M b] = 0` (Draft 6753). The abstract
`OwnerPlan` does not record this, so it is stated as a property of the plan (`FullRegimeNeed`),
satisfied by the concrete need.

For a type-one owner `j` (pair `q`, upper donor `q.k` with mark `h_i` of top `m = ht M`, lower donor
`q.i` with slot `a` and mark `h_a`), if the upper donor has type zero, `m < l` and `top(h_a) > m`,
then:
* the rows of `J_C` (or `J_B`) — `h_i`, `p`, the owner's slot, `h_a`, `a` — together with the two
  full-regime rows `h_i + value M b'`, `h_M` are fresh (`fresh_full_JC`): the four rows of `J_C`
  other than `h_i` have private tops above `m`, and the rest is `full_regime_fresh`;
* the full regime has probability `1/4` (`fresh_pair_zero_mean`, through `uniform_table`);
* on the full regime the upper source is one (`src_ge_fee_zero`, `extend_bounds`), so `S = 1`;
* hence `E(S | J_C) ≥ 1/4` and `E(S | J_B) ≥ 1/4` (`meanBounds_upper_full`): both `MeanBounds`
  fields for every `α ≤ 64` and `β ≤ 64`, whatever the lower donor.

This formalizes the cover of the span case `h_i = c1' + h_c2` (Draft 7629–7630, `J_gap7606.md`)
when the upper donor has type zero at a marked top.
-/

noncomputable section
namespace Reservations.Selection.System
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}

theorem sum_ind_two_zero :
    (∑ w : Fin 2 → F, ind (w 0 = 0 ∧ w 1 = 0)) = 1 := by
  rw [Fintype.sum_eq_single (0 : Fin 2 → F)]
  · simp [ind]
  · intro w hw
    have : ¬ (w 0 = 0 ∧ w 1 = 0) := by
      intro h0
      apply hw
      funext i
      fin_cases i
      · exact h0.1
      · exact h0.2
    simp [ind, this]

/-- Two fresh rows vanish together with probability `1/4`. -/
theorem fresh_pair_zero_mean [Fintype J] (complete : D.Coordinates) {r₀ r₁ : A}
    (fr : D.Fresh ![r₀, r₁]) :
    D.mean (fun x _ => ind (x r₀ = 0 ∧ x r₁ = 0)) = 1/4 := by
  have h := D.uniform_table complete fr (fun w => ind (w 0 = 0 ∧ w 1 = 0))
  have hm : D.mean (fun x _ => ind (x r₀ = 0 ∧ x r₁ = 0)) =
      D.E 0 (fun x => ind (x r₀ = 0 ∧ x r₁ = 0)) := by
    unfold mean
    congr 1
    funext x
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    unfold samples
    have : (Fintype.card (J → Bool) : ℝ) ≠ 0 := by positivity
    field_simp
  rw [hm]
  change D.E 0 (fun x => (fun (w : Fin 2 → F) => ind (w 0 = 0 ∧ w 1 = 0)) (observe ![r₀, r₁] x)) =
    1/4
  rw [h]
  have hc : (Fintype.card (Fin 2 → F) : ℝ) = 4 := by simp [F, ZMod.card]
  convert (show (1:ℝ) / 4 = 1/4 by norm_num) using 2
  · convert sum_ind_two_zero
  · convert hc

/-- The concrete type-zero need pays its full regime at a marked top (Draft 6753). -/
def FullRegimeNeed [Fintype J] {Z : D.Family} (w : OwnerPlan Z) : Prop :=
  ∀ (k M : J) (bM : Bool) (x : Mask A) (s : J → Bool), number (Z k).code = 0 →
    D.Top (D.ht M) (D.mark k) → x (D.mark k) = 0 → x (D.mark k + D.value M bM) = 0 →
    x (D.mark M) = 0 → w.zeroNeed k x s = 1

/-- The rows of the exempt panel and the two full-regime rows of a type-zero upper donor are
fresh when `m < l` and `top(h_a) > m`. -/
theorem fresh_full_JC (hh : D.Distinct) {j : J} (q : D.SinglePair j) {M : J} (bM : Bool)
    (top : D.Top (D.ht M) (D.mark q.k)) (hml : D.ht M < D.ht q.i) {T : ℕ}
    (ta : D.Top T (D.mark q.i)) (hT : D.ht M < T) (b : Bool) :
    D.Fresh (Sum.elim ![D.mark q.k, D.value q.k q.c, D.value j b, D.mark q.i, D.value q.i q.b]
      ![D.mark q.k + D.value M bM, D.mark M]) := by
  have e3 : D.ht q.i < D.ht q.k := q.earlier
  have e4 : D.ht q.k < D.ht j := q.below
  have hTl : T < D.ht q.i := D.lower_top ta (D.mark_lower q.i)
  have ff := full_regime_fresh hh bM top
  have tj := D.top j b
  have tk := D.top q.k q.c
  have tl := D.top q.i q.b
  -- tests of each row at the four high pivots
  have hM0 : ∀ l, D.ht M < l → D.test l (D.mark q.k) = 0 := fun l hl => top.1 l (by omega)
  have hM1 : ∀ l, D.ht M ≤ l → D.test l (D.mark q.k + D.value M bM) = 0 := by
    intro l hl
    rcases Nat.lt_or_ge (D.ht M) l with h | h
    · rw [map_add, top.1 l (by omega), (D.top M bM).1 l (by omega), add_zero]
    · have e : l = D.ht M := by omega
      rw [e, map_add, top.2, (D.top M bM).2]
      decide
  have hM2 : ∀ l, D.ht M ≤ l → D.test l (D.mark M) = 0 := fun l hl => D.mark_lower M l hl
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro u hu
    change (∑ i, u i • Sum.elim ![D.mark q.k, D.value q.k q.c, D.value j b, D.mark q.i,
      D.value q.i q.b] ![D.mark q.k + D.value M bM, D.mark M] i) = 0 at hu
    rw [Fintype.sum_sum_type, Fin.sum_univ_five, Fin.sum_univ_two] at hu
    simp only [Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.tail_cons,
      Matrix.head_cons] at hu
    -- pivot j
    have u2 : u (Sum.inl 2) = 0 := by
      have e := congrArg (D.test (D.ht j)) hu
      simp only [map_add, map_smul, map_zero, smul_eq_mul, hM0 (D.ht j) (by omega),
        hM1 (D.ht j) (by omega), hM2 (D.ht j) (by omega), tk.1 (D.ht j) (by omega),
        tl.1 (D.ht j) (by omega), ta.1 (D.ht j) (by omega), tj.2,
        mul_zero, mul_one, zero_add, add_zero] at e
      exact e
    -- pivot i = ht q.k
    have u1 : u (Sum.inl 1) = 0 := by
      have e := congrArg (D.test (D.ht q.k)) hu
      simp only [map_add, map_smul, map_zero, smul_eq_mul, hM0 (D.ht q.k) (by omega),
        hM1 (D.ht q.k) (by omega), hM2 (D.ht q.k) (by omega), tk.2, tl.1 (D.ht q.k) (by omega),
        ta.1 (D.ht q.k) (by omega), u2, zero_mul, mul_zero, mul_one, zero_add, add_zero] at e
      exact e
    -- pivot l = ht q.i
    have u4 : u (Sum.inl 4) = 0 := by
      have e := congrArg (D.test (D.ht q.i)) hu
      simp only [map_add, map_smul, map_zero, smul_eq_mul, hM0 (D.ht q.i) (by omega),
        hM1 (D.ht q.i) (by omega), hM2 (D.ht q.i) (by omega), tl.2, ta.1 (D.ht q.i) (by omega),
        u2, u1, zero_mul, mul_zero, mul_one, zero_add, add_zero] at e
      exact e
    -- pivot T = top(h_a)
    have u3 : u (Sum.inl 3) = 0 := by
      have e := congrArg (D.test T) hu
      simp only [map_add, map_smul, map_zero, smul_eq_mul, hM0 T hT, hM1 T hT.le,
        hM2 T hT.le, ta.2, u2, u1, u4, zero_mul, mul_zero, mul_one, zero_add, add_zero] at e
      exact e
    rw [u1, u2, u3, u4] at hu
    simp only [zero_smul, add_zero] at hu
    -- the remaining three rows are the full-regime rows
    have hz : combination ![D.mark q.k, D.mark q.k + D.value M bM, D.mark M]
        ![u (Sum.inl 0), u (Sum.inr 0), u (Sum.inr 1)] = 0 := by
      change (∑ i, ![u (Sum.inl 0), u (Sum.inr 0), u (Sum.inr 1)] i •
        ![D.mark q.k, D.mark q.k + D.value M bM, D.mark M] i) = 0
      rw [Fin.sum_univ_three]
      simpa [add_assoc] using hu
    have hz' := ff.inj (hz.trans (map_zero _).symm)
    have v0 : u (Sum.inl 0) = 0 := congrFun hz' 0
    have v1 : u (Sum.inr 0) = 0 := congrFun hz' 1
    have v2 : u (Sum.inr 1) = 0 := congrFun hz' 2
    funext i
    rcases i with i | i
    · fin_cases i
      · exact v0
      · exact u1
      · exact u2
      · exact u3
      · exact u4
    · fin_cases i
      · exact v1
      · exact v2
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
        exact hM1 l (by omega)
      · intro l hl
        exact hM2 l (by omega)

variable [Fintype J]

/-- The full-regime part of a pair of observed rows. -/
def fullFun (v : Fin 2 → F) (_ : Fin 0 → Bool) : ℝ := ind (v 0 = 0 ∧ v 1 = 0)

/-- `J_C` at stage `(b, C)` as a function of the five panel rows and three coins. -/
def jcFun {j : J} (q : D.SinglePair j) (b C : Bool) (w : Fin 5 → F) (t : Fin 3 → Bool) : ℝ :=
  ind (decide (w 2 = 0) = C ∧ decide (t 1 = b) = !C ∧ digit (w 1) (w 0) (decide (t 0 = q.c)) = 5) *
    ind (digit (w 4) (w 3) (decide (t 2 = q.b)) = 5)

/-- `J_B` at stage `(b, C)` as a function of the five panel rows and three coins. -/
def jbFun {j : J} (q : D.SinglePair j) (b C : Bool) (w : Fin 5 → F) (t : Fin 3 → Bool) : ℝ :=
  ind (decide (w 2 = 0) = C ∧ decide (t 1 = b) = false ∧
      digit (w 1) (w 0) (decide (t 0 = q.c)) = 3) *
    ind (digit (w 4) (w 3) (decide (t 2 = q.b)) = 3)

theorem stage_e55_jc {j : J} (q : D.SinglePair j) (p : D.Profile q.i) (b C : Bool) (x : Mask A)
    (s : J → Bool) :
    D.stage j b C (!C) x s * (Profile.single q).event 55 x s =
      jcFun q b C (observe ![D.mark q.k, D.value q.k q.c, D.value j b, D.mark q.i, D.value q.i q.b] x)
        (s ∘ ![q.k, j, q.i]) := by
  have h := stage_e55_gen q p b C (fun _ _ => 1) x s
  simp only [mul_one] at h
  rw [h]
  unfold ownerPart jcFun
  congr 1
  have e := addr_low_gen p q.b x s
  unfold ind
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (e.mp h1) h2
  · exact absurd (e.mpr h2) h1
  · rfl

theorem stage_e33_jb {j : J} (q : D.SinglePair j) (p : D.Profile q.i) (b C : Bool) (x : Mask A)
    (s : J → Bool) :
    D.stage j b C false x s * (Profile.single q).event 33 x s =
      jbFun q b C (observe ![D.mark q.k, D.value q.k q.c, D.value j b, D.mark q.i, D.value q.i q.b] x)
        (s ∘ ![q.k, j, q.i]) := by
  have h := stage_e33_gen q p b C (fun _ _ => 1) x s
  simp only [mul_one] at h
  rw [h]
  unfold ownerPartB jbFun
  congr 1
  have e := addr_lowB p q.b x s
  unfold ind
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (e.mp h1) h2
  · exact absurd (e.mpr h2) h1
  · rfl

theorem inj_kji {j : J} (q : D.SinglePair j) :
    Function.Injective (Sum.elim ![q.k, j, q.i] (Fin.elim0 : Fin 0 → J)) := by
  have e3 : D.ht q.i < D.ht q.k := q.earlier
  have e4 : D.ht q.k < D.ht j := q.below
  intro a c hac
  rcases a with a | a <;> rcases c with c | c
  · have h := congrArg D.ht hac
    fin_cases a <;> fin_cases c <;> simp at h ⊢ <;> omega
  · exact Fin.elim0 c
  · exact Fin.elim0 a
  · exact Fin.elim0 a

/-- The upper source is one on the full regime at an active negative upper slot. -/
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

/-- **Both mean bounds through the upper donor's full regime**: a type-one owner whose upper donor
has type zero with a marked top `m`, with `m < l` and `top(h_a) > m`, has `E(S | J_C) ≥ 1/4` and
`E(S | J_B) ≥ 1/4`; so both `MeanBounds` fields hold for `α ≤ 64` and `β ≤ 64`. -/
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

end Reservations.Selection.System
