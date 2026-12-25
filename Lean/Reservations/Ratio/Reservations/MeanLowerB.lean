import Reservations.MeanLowerGen

/-!
# meanB with a free lower donor

The `J_B` half of Draft 7614–7620 ("giving `1/4, 7/32` on `J_C, J_B`"). On `J_B` (owner key `33`,
both lower slots `b10`: active, bit one, negative) the lower donor is in own state B. When the
upper donor's mark has its top above the lower donor, the lower donor's panel is independent of
the owner's stage and of `J_B` given its own datum (`mean_mul_sum`), so its table source has the
unrestricted own-B mean `7/32` (`Profile.unrestricted_B`, `check_B`). Hence
`E(S | J_B) ≥ 7/32` and the `meanB` field holds for every bonus `β ≤ 56` (`meanB_free_gen`).
-/

noncomputable section
namespace Reservations.Selection.System
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}

theorem digit_b10 : ∀ (a h : F) (s : Bool), digit a h s = 3 ↔ h = 0 ∧ a = 1 ∧ s = false := by
  decide

/-- The symbol of a slot is `b10` exactly when it is active, in B, and negative. -/
theorem symbol_three {x : Mask A} {s : J → Bool} {i : J} {b : Bool} :
    D.symbol x s i b = 3 ↔ x (D.mark i) = 0 ∧ x (D.value i b) = 1 ∧ s i ≠ b := by
  unfold symbol
  rw [digit_b10]
  simp only [decide_eq_false_iff_not]

theorem key33_iff {j : J} (q : D.SinglePair j) (x : Mask A) (s : J → Bool) :
    ((Profile.single q).item x s).key = 33 ↔
      D.symbol x s q.i q.b = 3 ∧ D.symbol x s q.k q.c = 3 := by
  have hk : ((Profile.single q).item x s).key =
      10 * D.symbol x s q.i q.b + D.symbol x s q.k q.c := by
    unfold Profile.item retrieve
    rw [lookup_key]
    rfl
  rw [hk]
  have h1 := digit_range (x (D.value q.i q.b)) (x (D.mark q.i)) (decide (s q.i = q.b))
  have h2 := digit_range (x (D.value q.k q.c)) (x (D.mark q.k)) (decide (s q.k = q.c))
  change 1 ≤ D.symbol x s q.i q.b ∧ D.symbol x s q.i q.b ≤ 6 at h1
  change 1 ≤ D.symbol x s q.k q.c ∧ D.symbol x s q.k q.c ≤ 6 at h2
  omega

/-- The lower symbol is `b10` exactly when the donor's own datum is `(1, 0, zero != b)`. -/
theorem addr_lowB {i : J} (p : D.Profile i) (b : Bool) (x : Mask A) (s : J → Bool) :
    p.addr x s = ((1:F), (0:F), p.zero != b) ↔ D.symbol x s i b = 3 := by
  rw [symbol_three, Profile.addr_val]
  simp only [Prod.mk.injEq]
  by_cases hm : x (D.mark i) = 0
  · have hv : x (D.value i p.zero) = x (D.value i b) := active_bit p.zero b hm
    rw [hv]
    simp only [hm, true_and]
    clear hv
    rcases Bool.eq_false_or_eq_true p.zero with hz | hz <;>
    rcases Bool.eq_false_or_eq_true b with hb | hb <;>
    rcases Bool.eq_false_or_eq_true (s i) with hc | hc <;> simp [hz, hb, hc]
  · simp [hm]

section Gen
variable [Fintype J]

/-- The owner part on `J_B`: its own bit and coin (negative designation), and the upper `b10`. -/
def ownerPartB {j : J} (q : D.SinglePair j) (b C : Bool) : Draw J A := fun x s =>
  ind (decide (x (D.value j b) = 0) = C ∧ decide (s j = b) = false ∧ D.symbol x s q.k q.c = 3)

def ownerFunB {j : J} (q : D.SinglePair j) (b C : Bool) (w : Fin 3 → F) (t : Fin 2 → Bool) : ℝ :=
  ind (decide (w 2 = 0) = C ∧ decide (t 1 = b) = false ∧ digit (w 1) (w 0) (decide (t 0 = q.c)) = 3)

theorem ownerPartB_observe {j : J} (q : D.SinglePair j) (b C : Bool) (x : Mask A) (s : J → Bool) :
    ownerPartB q b C x s =
      ownerFunB q b C (observe ![D.mark q.k, D.value q.k q.c, D.value j b] x) (s ∘ ![q.k, j]) := rfl

theorem stage_e33_gen {j : J} (q : D.SinglePair j) (p : D.Profile q.i) (b C : Bool)
    (T : Draw J A) (x : Mask A) (s : J → Bool) :
    D.stage j b C false x s * ((Profile.single q).event 33 x s * T x s) =
      ownerPartB q b C x s *
        (if p.addr x s = ((1:F), (0:F), p.zero != q.b) then T x s else 0) := by
  have hmark : x (D.mark j) = x (D.value q.i q.b) + x (D.value q.k q.c) := by
    rw [q.pair, map_add]
  unfold stage Profile.event ownerPartB
  simp only [key33_iff, addr_lowB]
  by_cases h1 : D.symbol x s q.i q.b = 3 <;> by_cases h2 : D.symbol x s q.k q.c = 3
  · have a1 := (symbol_three.mp h1).2.1
    have a2 := (symbol_three.mp h2).2.1
    have hm : x (D.mark j) = 0 := by
      rw [hmark, a1, a2]
      decide
    simp [ind, h1, h2, hm]
  · simp [ind, h1, h2]
  · simp [ind, h1, h2]
  · simp [ind, h1, h2]

/-- **meanB with a free lower donor**: `E(S | J_B) ≥ 7/32`. -/
theorem meanB_free_gen (reg : D.Regular) (hh : D.Distinct) (Z : D.Family) (w : OwnerPlan Z)
    {j : J} (q : D.SinglePair j) (hpc : ¬ D.pairedChild j) (G : FreeRead (Z q.i))
    (hcode : number (Z q.i).code ≠ 0) (hlow : number (Z q.i).code < 330)
    {m : ℕ} (top : D.Top m (D.mark q.k)) (hm : D.ht q.i < m)
    (hfl : ∀ x s, x (D.mark q.i) = 0 → s q.i ≠ q.b →
      ¬ (number (Z q.i).code = 100 ∧ ((Z q.i).item x s).key = 33) → 0 ≤ w.floor q.i q.b x s)
    (b C : Bool) :
    (7/32 : ℝ) / 32 ≤
      D.stageMean j b C false
        (panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b)) := by
  have e3 : D.ht q.i < D.ht q.k := q.earlier
  have e4 : D.ht q.k < D.ht j := q.below
  have hji : j ≠ q.i := fun e => by have := congrArg D.ht e; omega
  have nm : m < D.n := by
    by_contra h
    push Not at h
    have h0 := D.mark_below q.k m h
    rw [top.2] at h0
    exact one_ne_zero h0
  have fresh : D.Fresh (Sum.elim G.rows ![D.mark q.k, D.value q.k q.c, D.value j b]) := by
    apply D.fresh_sum3 G.fresh top (D.top q.k q.c) (D.top j b) nm (D.bound q.k) (D.bound j)
      (G.low m hm) (G.low _ e3) (G.low _ (e3.trans e4))
    · intro l hl
      exact D.mark_lower q.k l hl
    · intro l hl
      exact D.mark_lower q.k l (by omega)
    · intro l hl
      exact (D.top q.k q.c).1 l (by omega)
  have inj : Function.Injective (Sum.elim G.coins ![q.k, j]) := by
    intro a c hac
    rcases a with a | a <;> rcases c with c | c
    · exact congrArg Sum.inl (G.coin_inj hac)
    · have h1 := G.coin_le a
      have h2 := congrArg D.ht hac
      fin_cases c <;> simp at h2 <;> omega
    · have h1 := G.coin_le c
      have h2 := congrArg D.ht hac
      fin_cases a <;> simp at h2 <;> omega
    · have h2 := congrArg D.ht hac
      fin_cases a <;> fin_cases c <;> simp at h2 ⊢ <;> omega
  set σ : Data := ((1:F), (0:F), (Z q.i).zero != q.b)
  let T : Draw J A := fun x s => tableSource (Z q.i).code ((Z q.i).read x s)
  let lowerG : (G.R → F) → (G.U → Bool) → ℝ := fun v t =>
    if (encode (G.rd v t)).1 = σ then tableSource (Z q.i).code (G.rd v t) else 0
  let indG : (G.R → F) → (G.U → Bool) → ℝ := fun v t =>
    if (encode (G.rd v t)).1 = σ then 1 else 0
  have lowerObs : ∀ x s, (if (Z q.i).addr x s = σ then T x s else 0) =
      lowerG (observe G.rows x) (s ∘ G.coins) := by
    intro x s
    simp only [T, lowerG, Profile.addr, G.read_eq]
  have indObs : ∀ x s, (if (Z q.i).addr x s = σ then (1:ℝ) else 0) =
      indG (observe G.rows x) (s ∘ G.coins) := by
    intro x s
    simp only [indG, Profile.addr, G.read_eq]
  have point : ∀ x s, (Profile.single q).event 33 x s * T x s ≤
      panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b) x s := by
    intro x s
    unfold panelExcess clipSum
    by_cases he : ((Profile.single q).item x s).key = 33
    · have ev : (Profile.single q).event 33 x s = 1 := by simp [Profile.event, ind, he]
      rw [ev, one_mul, one_mul]
      obtain ⟨h1, _⟩ := (key33_iff q x s).mp he
      obtain ⟨act, _, hn⟩ := symbol_three.mp h1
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
        exact hn
      have hsrc := src_ge_table Z w hji act hn hlow blind (hfl x s act hn)
        (hfl x (flip j s) act hn')
      have r0 := (w.src_range j q.k q.c x s).1
      have r1 := (w.src_range j q.i q.b x s).2
      exact hsrc.trans (le_min r1 (by linarith))
    · have ev : (Profile.single q).event 33 x s = 0 := by simp [Profile.event, ind, he]
      rw [ev, zero_mul, zero_mul]
  refine le_trans ?_ (D.stage_mono j b C false point)
  have hmean : D.stageMean j b C false (fun x s => (Profile.single q).event 33 x s * T x s) =
      8 * (D.mean (fun x s => lowerG (observe G.rows x) (s ∘ G.coins)) *
        D.mean (fun x s => ownerFunB q b C
          (observe ![D.mark q.k, D.value q.k q.c, D.value j b] x) (s ∘ ![q.k, j]))) := by
    unfold stageMean
    rw [show (fun x s => D.stage j b C false x s * ((Profile.single q).event 33 x s * T x s)) =
        (fun x s => lowerG (observe G.rows x) (s ∘ G.coins) *
          ownerFunB q b C (observe ![D.mark q.k, D.value q.k q.c, D.value j b] x) (s ∘ ![q.k, j]))
        from funext fun x => funext fun s => by
          rw [stage_e33_gen q (Z q.i) b C T x s, ownerPartB_observe, mul_comm, lowerObs]]
    rw [D.mean_mul_sum reg.complete fresh inj]
  have hown : D.mean (fun x s => ownerFunB q b C
      (observe ![D.mark q.k, D.value q.k q.c, D.value j b] x) (s ∘ ![q.k, j])) = 1/32 := by
    have freq := (Profile.single q).type1_freq reg hh (code_single q hpc) b C false 33 (by decide)
    unfold stageMean at freq
    rw [show (fun x s => D.stage j b C false x s * (Profile.single q).event 33 x s) =
        (fun x s => indG (observe G.rows x) (s ∘ G.coins) *
          ownerFunB q b C (observe ![D.mark q.k, D.value q.k q.c, D.value j b] x) (s ∘ ![q.k, j]))
        from funext fun x => funext fun s => by
          have h := stage_e33_gen q (Z q.i) b C (fun _ _ => 1) x s
          simp only [mul_one] at h
          rw [h, ownerPartB_observe, mul_comm, indObs]] at freq
    rw [D.mean_mul_sum reg.complete fresh inj] at freq
    have hind := (Z q.i).mean_addr reg hh σ
    rw [show (fun x s => if (Z q.i).addr x s = σ then (1:ℝ) else 0) =
        (fun x s => indG (observe G.rows x) (s ∘ G.coins))
        from funext fun x => funext fun s => indObs x s] at hind
    rw [hind] at freq
    linarith
  have hlow' : (7/32 : ℝ) / 8 ≤
      D.mean (fun x s => lowerG (observe G.rows x) (s ∘ G.coins)) := by
    have u := (Z q.i).unrestricted_B reg hh hcode ((Z q.i).zero != q.b)
    rw [show (fun x s => if (Z q.i).addr x s = ((1:F), (0:F), (Z q.i).zero != q.b) then
          tableSource (Z q.i).code ((Z q.i).read x s) else 0) =
        (fun x s => lowerG (observe G.rows x) (s ∘ G.coins))
        from funext fun x => funext fun s => lowerObs x s] at u
    linarith
  rw [hmean, hown]
  linarith

/-- The `meanB` field of `MeanBounds` at an owner with a free lower donor (single, or double of
layout `31x`, `32x`), for every bonus `β ≤ 56`. -/
theorem meanB_free (reg : D.Regular) (hh : D.Distinct) (Z : D.Family) (w : OwnerPlan Z)
    {j : J} (q : D.SinglePair j) (hpc : ¬ D.pairedChild j) (G : FreeRead (Z q.i))
    (hcode : number (Z q.i).code ≠ 0) (hlow : number (Z q.i).code < 330)
    {m : ℕ} (top : D.Top m (D.mark q.k)) (hm : D.ht q.i < m)
    (hfl : ∀ x s, x (D.mark q.i) = 0 → s q.i ≠ q.b →
      ¬ (number (Z q.i).code = 100 ∧ ((Z q.i).item x s).key = 33) → 0 ≤ w.floor q.i q.b x s)
    (hβ : (w.numbers j).β ≤ 56) (b C : Bool) :
    (w.numbers j).takeB ≤
      D.stageMean j b C false
        (panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b)) := by
  have h := meanB_free_gen reg hh Z w q hpc G hcode hlow top hm hfl b C
  unfold Totals.takeB
  linarith

end Gen
end Reservations.Selection.System
