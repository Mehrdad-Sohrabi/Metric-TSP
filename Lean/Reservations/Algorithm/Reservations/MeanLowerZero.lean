import Reservations.ReadableIndep

/-!
# The case `l < m` for a type-zero lower donor

Manuscript Draft 7472–7473 ("At type 0 use `I` as `X_s`") and 7614–7620. A type-zero lower donor
(layout `000`) has no table source: its source comes from its own statement, whose floor is
`E` times the fee interpolated from its `need` to the cap one with stage mean `1/2`
(`extendFee`, `extend_mean`). With needs readable at their owner's level (`NeedsReadable`, as
in `ChildEarly`), the lower source is readable at `ht q.i + 1`, while the owner's own slot, the
upper donor's slot and mark (top `m > ht q.i`) and their coins lie above that level. By
`mean_mul_readable` the lower source is independent of the owner part of the stage and of the
exempt panel, so
`E(S | J_C) ≥ E(X_low | own stage) ≥ 1/2` and likewise on `J_B`
(`meanC_zero_lower`, `meanB_zero_lower`), i.e. `meanC` for `α ≤ 192` and `meanB` for `β ≤ 128`.
-/

noncomputable section
namespace Reservations.Selection.System
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}

/-- A row with a top above every row of `b` stays on top after adding `b`. -/
theorem top_add_of_below {a b : A} {T : ℕ} (ha : D.Top T a) (hb : D.Below T b) : D.Top T (b + a) := by
  constructor
  · intro l hl
    rw [map_add, hb l (by omega), ha.1 l hl, add_zero]
  · rw [map_add, hb T le_rfl, ha.2, zero_add]

/-- Three rows with increasing tops in `[L, n)`: every nonzero combination has a top there. -/
theorem highRows3 {a₀ a₁ a₂ : A} {k₀ k₁ k₂ L : ℕ} (t₀ : D.Top k₀ a₀) (t₁ : D.Top k₁ a₁)
    (t₂ : D.Top k₂ a₂) (h01 : k₀ < k₁) (h12 : k₁ < k₂) (hn : k₂ < D.n) (hL : L ≤ k₀) :
    D.HighRows L ![a₀, a₁, a₂] := by
  intro u hu
  have hc : combination ![a₀, a₁, a₂] u = u 0 • a₀ + u 1 • a₁ + u 2 • a₂ := by
    change (∑ i, u i • ![a₀, a₁, a₂] i) = _
    rw [Fin.sum_univ_three]
    rfl
  have below (k : ℕ) (a : A) (t : D.Top k a) (K : ℕ) (hK : k < K) (c : F) : D.Below K (c • a) := by
    intro l hl
    rw [map_smul, t.1 l (by omega), smul_zero]
  rw [hc]
  rcases binary (u 2) with h2 | h2
  · rcases binary (u 1) with h1 | h1
    · rcases binary (u 0) with h0 | h0
      · exfalso
        apply hu
        funext i
        fin_cases i
        · exact h0
        · exact h1
        · exact h2
      · refine ⟨k₀, hL, by omega, ?_⟩
        rw [h0, h1, h2, zero_smul, zero_smul, one_smul, add_zero, add_zero]
        exact t₀
    · refine ⟨k₁, by omega, by omega, ?_⟩
      rw [h1, h2, zero_smul, one_smul, add_zero]
      exact top_add_of_below t₁ (below k₀ a₀ t₀ k₁ h01 (u 0))
  · refine ⟨k₂, by omega, hn, ?_⟩
    rw [h2, one_smul]
    apply top_add_of_below t₂
    intro l hl
    rw [map_add, (below k₀ a₀ t₀ k₂ (by omega) (u 0)) l hl, (below k₁ a₁ t₁ k₂ h12 (u 1)) l hl,
      add_zero]

section Zero
variable [Fintype J]

theorem code_zero_empty {Z : D.Family} {i : J} (h0 : number (Z i).code = 0) :
    ∃ no, Z i = .empty no := by
  cases hp : Z i with
  | empty no => exact ⟨no, rfl⟩
  | single q =>
    rw [hp] at h0
    simp only [Profile.code] at h0
    split_ifs at h0 <;> simp [number] at h0
  | double P =>
    have := code_double P
    rw [hp] at h0
    omega

/-- The stage of an owner at a negative slot is the indicator of its own datum. -/
theorem stage_addr {i : J} (p : D.Profile i) (b C : Bool) (x : Mask A) (s : J → Bool) :
    D.stage i b C false x s =
      if p.addr x s = ((if C then (0:F) else 1), (0:F), p.zero != b) then 1 else 0 := by
  have key : p.addr x s = ((if C then (0:F) else 1), (0:F), p.zero != b) ↔
      (x (D.mark i) = 0 ∧ decide (x (D.value i b) = 0) = C ∧ decide (s i = b) = false) := by
    cases C
    · rw [show ((if false = true then (0:F) else 1), (0:F), p.zero != b) =
          ((1:F), (0:F), p.zero != b) from rfl, addr_lowB, symbol_three]
      constructor
      · rintro ⟨hm, hv, hn⟩
        refine ⟨hm, ?_, by simpa using hn⟩
        simp [hv]
      · rintro ⟨hm, hv, hn⟩
        refine ⟨hm, ?_, by simpa using hn⟩
        rcases binary (x (D.value i b)) with z | z
        · simp [z] at hv
        · exact z
    · rw [show ((if true = true then (0:F) else 1), (0:F), p.zero != b) =
          ((0:F), (0:F), p.zero != b) from rfl, addr_low_gen, symbol_five]
      constructor
      · rintro ⟨hm, hv, hn⟩
        exact ⟨hm, by simpa using hv, by simpa using hn⟩
      · rintro ⟨hm, hv, hn⟩
        exact ⟨hm, by simpa using hv, by simpa using hn⟩
  unfold stage ind
  by_cases hc : x (D.mark i) = 0 ∧ decide (x (D.value i b) = 0) = C ∧ decide (s i = b) = false
  · rw [ite_eq_left hc, ite_eq_left (key.mpr hc)]
  · rw [ite_eq_right hc, ite_eq_right (mt key.mp hc)]

/-- The type-zero source dominates the interpolated fee at the donor's own negative stage. -/
theorem src_ge_fee_zero (reg : D.Regular) (hh : D.Distinct) (Z : D.Family) (w : OwnerPlan Z)
    (hw : NeedsReadable w) {l i : J} (b C : Bool) (hl : D.ht i < D.ht l)
    (h0 : number (Z i).code = 0) {x : Mask A} {s : J → Bool}
    (act : x (D.mark i) = 0) (hC : decide (x (D.value i b) = 0) = C) (hn : s i ≠ b) :
    D.extendFee i b C (w.zeroNeed i) (fun _ _ => 1) (1/2) x s ≤ w.src l i b x s := by
  obtain ⟨no, hp⟩ := code_zero_empty h0
  have lo := w.zeroBudget i no hp b C
  have hi : (1/2 : ℝ) ≤ D.stageMean i b C false (fun _ _ => 1) := by
    have h8 := (Z i).mean_addr reg hh ((if C then (0:F) else 1), (0:F), (Z i).zero != b)
    unfold stageMean
    simp only [mul_one]
    rw [show (fun x s => D.stage i b C false x s) = (fun x s => if (Z i).addr x s =
        ((if C then (0:F) else 1), (0:F), (Z i).zero != b) then (1:ℝ) else 0) from
      funext fun x => funext fun s => stage_addr (Z i) b C x s, h8]
    norm_num
  have hb := D.extend_bounds (fun x s => (w.zeroRange i x s).2) lo hi
  have fee (x' : Mask A) (s' : J → Bool) (act' : x' (D.mark i) = 0)
      (hC' : decide (x' (D.value i b) = 0) = C) (hn' : s' i ≠ b) :
      D.extendFee i b C (w.zeroNeed i) (fun _ _ => 1) (1/2) x' s' ≤ slotSourceF Z w.floor i b x' s' := by
    have e1 := (hb x' s').2
    have e0 := (w.zeroRange i x' s').1.trans (hb x' s').1
    unfold slotSourceF
    rw [ite_eq_right hn']
    have n33 : ¬ (x' (D.mark i) = 0 ∧ number (Z i).code = 100 ∧ ((Z i).item x' s').key = 33) := by
      rintro ⟨_, h1, _⟩
      omega
    rw [ite_eq_right n33]
    have hfl : w.floor i b x' s' = 5/6 * D.extendFee i b C (w.zeroNeed i) (fun _ _ => 1) (1/2) x' s' := by
      unfold OwnerPlan.floor
      rw [ite_eq_left h0, hC']
    have hsf : w.floor i b x' s' ≤ slotFloorF Z w.floor i b x' s' := by
      unfold slotFloorF
      rw [ite_eq_left act']
      linarith [base_le Z i b x' s']
    rw [hfl] at hsf
    apply le_min e1
    rw [le_div_iff₀ (by norm_num)]
    calc D.extendFee i b C (w.zeroNeed i) (fun _ _ => 1) (1/2) x' s' * (5/6)
        = 5/6 * D.extendFee i b C (w.zeroNeed i) (fun _ _ => 1) (1/2) x' s' := by ring
      _ ≤ slotFloorF Z w.floor i b x' s' := hsf
      _ ≤ max 0 (slotFloorF Z w.floor i b x' s') := le_max_right _ _
  have hfl' : (flip l s) i = s i := by
    simp only [flip]
    rw [ite_eq_right (fun e => by rw [e] at hl; exact lt_irrefl _ hl)]
  have hro := (readable_floor w hw i b).2
  have feq : D.extendFee i b C (w.zeroNeed i) (fun _ _ => 1) (1/2) x (flip l s) =
      D.extendFee i b C (w.zeroNeed i) (fun _ _ => 1) (1/2) x s := by
    unfold extendFee
    have hz := ((hw i).1).2 x (flip l s) s (fun k hk => by
      simp only [flip]
      rw [ite_eq_right (fun e => by rw [e] at hk; omega)])
    rw [hz]
  unfold OwnerPlan.src freeMin
  apply le_min (fee x s act hC hn)
  rw [← feq]
  exact fee x (flip l s) act hC (by rw [hfl']; exact hn)

/-- The stage mean of the constant one at a negative stage. -/
theorem stage_one (reg : D.Regular) (hh : D.Distinct) {i : J} (p : D.Profile i) (b C : Bool) :
    D.stageMean i b C false (fun _ _ => 1) = 1 := by
  have h8 := p.mean_addr reg hh ((if C then (0:F) else 1), (0:F), p.zero != b)
  unfold stageMean
  simp only [mul_one]
  rw [show (fun x s => D.stage i b C false x s) = (fun x s => if p.addr x s =
      ((if C then (0:F) else 1), (0:F), p.zero != b) then (1:ℝ) else 0) from
    funext fun x => funext fun s => stage_addr p b C x s, h8]
  norm_num

/-- The lower part on the donor's own negative stage: at least `1/2` times the stage weight. -/
theorem lower_zero_mean (reg : D.Regular) (hh : D.Distinct) (Z : D.Family) (w : OwnerPlan Z)
    (hw : NeedsReadable w) {l i : J} (b C : Bool) (hl : D.ht i < D.ht l)
    (h0 : number (Z i).code = 0) :
    1/16 ≤ D.mean (fun x s => if (Z i).addr x s = ((if C then (0:F) else 1), (0:F), (Z i).zero != b)
      then w.src l i b x s else 0) := by
  obtain ⟨no, hp⟩ := code_zero_empty h0
  set e := D.extendFee i b C (w.zeroNeed i) (fun _ _ => 1) (1/2)
  have pt : ∀ x s, D.stage i b C false x s * e x s ≤
      (if (Z i).addr x s = ((if C then (0:F) else 1), (0:F), (Z i).zero != b)
        then w.src l i b x s else 0) := by
    intro x s
    have hsa := stage_addr (Z i) b C x s
    by_cases ha : (Z i).addr x s = ((if C then (0:F) else 1), (0:F), (Z i).zero != b)
    · rw [ite_eq_left ha] at hsa ⊢
      rw [hsa, one_mul]
      have hst : D.stage i b C false x s = 1 := hsa
      unfold stage ind at hst
      have hc : x (D.mark i) = 0 ∧ decide (x (D.value i b) = 0) = C ∧ decide (s i = b) = false := by
        by_contra hc
        rw [ite_eq_right hc] at hst
        norm_num at hst
      exact src_ge_fee_zero reg hh Z w hw b C hl h0 hc.1 hc.2.1 (by simpa using hc.2.2)
    · rw [ite_eq_right ha] at hsa ⊢
      rw [hsa, zero_mul]
  have m1 := D.mean_mono pt
  have em : D.stageMean i b C false e = 1/2 :=
    D.extend_mean (w.zeroBudget i no hp b C) (by rw [stage_one reg hh (Z i) b C]; norm_num)
  unfold stageMean at em
  linarith

/-- **meanC with a free type-zero lower donor**: `E(S | J_C) ≥ 1/2`. -/
theorem meanC_zero_lower (reg : D.Regular) (hh : D.Distinct) (Z : D.Family) (w : OwnerPlan Z)
    (hw : NeedsReadable w) {j : J} (q : D.SinglePair j) (hpc : ¬ D.pairedChild j)
    (h0 : number (Z q.i).code = 0) {m : ℕ} (top : D.Top m (D.mark q.k)) (hm : D.ht q.i < m)
    (b C : Bool) :
    (1:ℝ)/64 ≤
      D.stageMean j b C (!C)
        (panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b)) := by
  have e3 : D.ht q.i < D.ht q.k := q.earlier
  have e4 : D.ht q.k < D.ht j := q.below
  have mk : m < D.ht q.k := by
    by_contra h
    push Not at h
    have h0' := D.mark_lower q.k m h
    rw [top.2] at h0'
    exact one_ne_zero h0'
  set σ : Data := ((0:F), (0:F), (Z q.i).zero != q.b)
  have hhigh : D.HighRows (D.ht q.i + 1) ![D.mark q.k, D.value q.k q.c, D.value j b] :=
    highRows3 top (D.top q.k q.c) (D.top j b) mk e4 (D.bound j) (by omega)
  have hinj : Function.Injective ![q.k, j] := by
    intro a c hac
    have h := congrArg D.ht hac
    fin_cases a <;> fin_cases c <;> simp at h ⊢ <;> omega
  have hjL : ∀ u, D.ht q.i + 1 ≤ D.ht (![q.k, j] u) := by
    intro u
    fin_cases u <;> simp <;> omega
  have hr1 : D.Readable (D.ht q.i + 1)
      (fun x s => if (Z q.i).addr x s = σ then w.src j q.i q.b x s else 0) :=
    Readable.comp₂ (readable_addr (Z q.i)) (readable_src w hw j q.i q.b)
      (fun a v => if a = σ then v else 0)
  have hind : D.Readable (D.ht q.i + 1) (fun x s => if (Z q.i).addr x s = σ then (1:ℝ) else 0) :=
    (readable_addr (Z q.i)).comp (fun a => if a = σ then (1:ℝ) else 0)
  have point : ∀ x s, (Profile.single q).event 55 x s * w.src j q.i q.b x s ≤
      panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b) x s := by
    intro x s
    unfold panelExcess clipSum
    have r0 := (w.src_range j q.k q.c x s).1
    have r1 := (w.src_range j q.i q.b x s).2
    have ev : 0 ≤ (Profile.single q).event 55 x s := by unfold Profile.event; exact ind_nonneg _
    exact mul_le_mul_of_nonneg_left (le_min r1 (by linarith)) ev
  refine le_trans ?_ (D.stage_mono j b C (!C) point)
  have hmean : D.stageMean j b C (!C)
      (fun x s => (Profile.single q).event 55 x s * w.src j q.i q.b x s) =
      8 * (D.mean (fun x s => if (Z q.i).addr x s = σ then w.src j q.i q.b x s else 0) *
        D.mean (fun x s => ownerFun q b C
          (observe ![D.mark q.k, D.value q.k q.c, D.value j b] x) (s ∘ ![q.k, j]))) := by
    unfold stageMean
    rw [show (fun x s => D.stage j b C (!C) x s *
          ((Profile.single q).event 55 x s * w.src j q.i q.b x s)) =
        (fun x s => (if (Z q.i).addr x s = σ then w.src j q.i q.b x s else 0) *
          ownerFun q b C (observe ![D.mark q.k, D.value q.k q.c, D.value j b] x) (s ∘ ![q.k, j]))
        from funext fun x => funext fun s => by
          rw [stage_e55_gen q (Z q.i) b C (w.src j q.i q.b) x s, ownerPart_observe, mul_comm]]
    rw [D.mean_mul_readable hr1 hhigh ![q.k, j] hinj hjL]
  have hown : D.mean (fun x s => ownerFun q b C
      (observe ![D.mark q.k, D.value q.k q.c, D.value j b] x) (s ∘ ![q.k, j])) = 1/32 := by
    have freq := (Profile.single q).type1_freq reg hh (code_single q hpc) b C (!C) 55 (by decide)
    unfold stageMean at freq
    rw [show (fun x s => D.stage j b C (!C) x s * (Profile.single q).event 55 x s) =
        (fun x s => (if (Z q.i).addr x s = σ then (1:ℝ) else 0) *
          ownerFun q b C (observe ![D.mark q.k, D.value q.k q.c, D.value j b] x) (s ∘ ![q.k, j]))
        from funext fun x => funext fun s => by
          have h := stage_e55_gen q (Z q.i) b C (fun _ _ => 1) x s
          simp only [mul_one] at h
          rw [h, ownerPart_observe, mul_comm]] at freq
    rw [D.mean_mul_readable hind hhigh ![q.k, j] hinj hjL, (Z q.i).mean_addr reg hh σ] at freq
    linarith
  have hlow := lower_zero_mean reg hh Z w hw (l := j) q.b true (by omega) h0
  have hσ : (((if true then (0:F) else 1), (0:F), (Z q.i).zero != q.b) : Data) = σ := rfl
  rw [hσ] at hlow
  rw [hmean, hown]
  linarith

/-- **meanB with a free type-zero lower donor**: `E(S | J_B) ≥ 1/2`. -/
theorem meanB_zero_lower (reg : D.Regular) (hh : D.Distinct) (Z : D.Family) (w : OwnerPlan Z)
    (hw : NeedsReadable w) {j : J} (q : D.SinglePair j) (hpc : ¬ D.pairedChild j)
    (h0 : number (Z q.i).code = 0) {m : ℕ} (top : D.Top m (D.mark q.k)) (hm : D.ht q.i < m)
    (b C : Bool) :
    (1:ℝ)/64 ≤
      D.stageMean j b C false
        (panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b)) := by
  have e3 : D.ht q.i < D.ht q.k := q.earlier
  have e4 : D.ht q.k < D.ht j := q.below
  have mk : m < D.ht q.k := by
    by_contra h
    push Not at h
    have h0' := D.mark_lower q.k m h
    rw [top.2] at h0'
    exact one_ne_zero h0'
  set σ : Data := ((1:F), (0:F), (Z q.i).zero != q.b)
  have hhigh : D.HighRows (D.ht q.i + 1) ![D.mark q.k, D.value q.k q.c, D.value j b] :=
    highRows3 top (D.top q.k q.c) (D.top j b) mk e4 (D.bound j) (by omega)
  have hinj : Function.Injective ![q.k, j] := by
    intro a c hac
    have h := congrArg D.ht hac
    fin_cases a <;> fin_cases c <;> simp at h ⊢ <;> omega
  have hjL : ∀ u, D.ht q.i + 1 ≤ D.ht (![q.k, j] u) := by
    intro u
    fin_cases u <;> simp <;> omega
  have hr1 : D.Readable (D.ht q.i + 1)
      (fun x s => if (Z q.i).addr x s = σ then w.src j q.i q.b x s else 0) :=
    Readable.comp₂ (readable_addr (Z q.i)) (readable_src w hw j q.i q.b)
      (fun a v => if a = σ then v else 0)
  have hind : D.Readable (D.ht q.i + 1) (fun x s => if (Z q.i).addr x s = σ then (1:ℝ) else 0) :=
    (readable_addr (Z q.i)).comp (fun a => if a = σ then (1:ℝ) else 0)
  have point : ∀ x s, (Profile.single q).event 33 x s * w.src j q.i q.b x s ≤
      panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b) x s := by
    intro x s
    unfold panelExcess clipSum
    have r0 := (w.src_range j q.k q.c x s).1
    have r1 := (w.src_range j q.i q.b x s).2
    have ev : 0 ≤ (Profile.single q).event 33 x s := by unfold Profile.event; exact ind_nonneg _
    exact mul_le_mul_of_nonneg_left (le_min r1 (by linarith)) ev
  refine le_trans ?_ (D.stage_mono j b C false point)
  have hmean : D.stageMean j b C false
      (fun x s => (Profile.single q).event 33 x s * w.src j q.i q.b x s) =
      8 * (D.mean (fun x s => if (Z q.i).addr x s = σ then w.src j q.i q.b x s else 0) *
        D.mean (fun x s => ownerFunB q b C
          (observe ![D.mark q.k, D.value q.k q.c, D.value j b] x) (s ∘ ![q.k, j]))) := by
    unfold stageMean
    rw [show (fun x s => D.stage j b C false x s *
          ((Profile.single q).event 33 x s * w.src j q.i q.b x s)) =
        (fun x s => (if (Z q.i).addr x s = σ then w.src j q.i q.b x s else 0) *
          ownerFunB q b C (observe ![D.mark q.k, D.value q.k q.c, D.value j b] x) (s ∘ ![q.k, j]))
        from funext fun x => funext fun s => by
          rw [stage_e33_gen q (Z q.i) b C (w.src j q.i q.b) x s, ownerPartB_observe, mul_comm]]
    rw [D.mean_mul_readable hr1 hhigh ![q.k, j] hinj hjL]
  have hown : D.mean (fun x s => ownerFunB q b C
      (observe ![D.mark q.k, D.value q.k q.c, D.value j b] x) (s ∘ ![q.k, j])) = 1/32 := by
    have freq := (Profile.single q).type1_freq reg hh (code_single q hpc) b C false 33 (by decide)
    unfold stageMean at freq
    rw [show (fun x s => D.stage j b C false x s * (Profile.single q).event 33 x s) =
        (fun x s => (if (Z q.i).addr x s = σ then (1:ℝ) else 0) *
          ownerFunB q b C (observe ![D.mark q.k, D.value q.k q.c, D.value j b] x) (s ∘ ![q.k, j]))
        from funext fun x => funext fun s => by
          have h := stage_e33_gen q (Z q.i) b C (fun _ _ => 1) x s
          simp only [mul_one] at h
          rw [h, ownerPartB_observe, mul_comm]] at freq
    rw [D.mean_mul_readable hind hhigh ![q.k, j] hinj hjL, (Z q.i).mean_addr reg hh σ] at freq
    linarith
  have hlow := lower_zero_mean reg hh Z w hw (l := j) q.b false (by omega) h0
  have hσ : (((if false = true then (0:F) else 1), (0:F), (Z q.i).zero != q.b) : Data) = σ := rfl
  rw [hσ] at hlow
  rw [hmean, hown]
  linarith

/-- The `meanC` and `meanB` fields at a free type-zero lower donor, for `α ≤ 192`, `β ≤ 128`. -/
theorem means_zero_lower (reg : D.Regular) (hh : D.Distinct) (Z : D.Family) (w : OwnerPlan Z)
    (hw : NeedsReadable w) {j : J} (q : D.SinglePair j) (hpc : ¬ D.pairedChild j)
    (h0 : number (Z q.i).code = 0) {m : ℕ} (top : D.Top m (D.mark q.k)) (hm : D.ht q.i < m)
    (hα : (w.numbers j).α ≤ 192) (hβ : (w.numbers j).β ≤ 128) (b C : Bool) :
    (w.numbers j).takeC ≤
        D.stageMean j b C (!C)
          (panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b)) ∧
      (w.numbers j).takeB ≤
        D.stageMean j b C false
          (panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b)) := by
  have h1 := meanC_zero_lower reg hh Z w hw q hpc h0 top hm b C
  have h2 := meanB_zero_lower reg hh Z w hw q hpc h0 top hm b C
  unfold Totals.takeC Totals.takeB
  constructor <;> linarith

end Zero
end Reservations.Selection.System
