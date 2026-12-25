import Reservations.CaseSplit

/-!
# meanC with a free lower donor, for every represented lower layout below `330`

`MeanLower.lean` proves the bound for a singly represented lower donor. Here the same argument is
run for any lower donor whose own readout is a function of fresh rows at or below its index and
of distinct coins at or below it (`FreeRead`), which covers the single profiles (layouts `100`,
`200`, `freeSingle`) and the double profiles (layouts `31x`, `32x`; `33x` needs the history
increments in `booked`, `freeDouble`). The conclusion is the same: when the upper donor's mark has
its top above the lower donor, `E(S | J_C) ≥ 1/4` (type one) or `3/8` (types two and three), so
`meanC` holds for every bonus `α ≤ 64` (`meanC_free_lower`).
-/

noncomputable section
namespace Reservations.Selection.System
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}

/-- A profile whose readout is a function of fresh rows (at or below the owner's index) and of
distinct coins of owners at or below it. -/
structure FreeRead {i : J} (p : D.Profile i) where
  R : Type
  U : Type
  fR : Fintype R
  fU : Fintype U
  rows : R → A
  coins : U → J
  rd : (R → F) → (U → Bool) → Readout
  fresh : D.Fresh rows
  low : ∀ k, D.ht i < k → ∀ t, D.Below k (rows t)
  coin_le : ∀ u, D.ht (coins u) ≤ D.ht i
  coin_inj : Function.Injective coins
  read_eq : ∀ x s, p.read x s = rd (observe rows x) (s ∘ coins)

attribute [instance] FreeRead.fR FreeRead.fU

/-- The lower symbol is `c00` exactly when the donor's own datum is `(0, 0, zero != b)`. -/
theorem addr_low_gen {i : J} (p : D.Profile i) (b : Bool) (x : Mask A) (s : J → Bool) :
    p.addr x s = ((0:F), (0:F), p.zero != b) ↔ D.symbol x s i b = 5 := by
  rw [symbol_five, Profile.addr_val]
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

theorem stage_e55_gen {j : J} (q : D.SinglePair j) (p : D.Profile q.i) (b C : Bool)
    (T : Draw J A) (x : Mask A) (s : J → Bool) :
    D.stage j b C (!C) x s * ((Profile.single q).event 55 x s * T x s) =
      ownerPart q b C x s *
        (if p.addr x s = ((0:F), (0:F), p.zero != q.b) then T x s else 0) := by
  have hmark : x (D.mark j) = x (D.value q.i q.b) + x (D.value q.k q.c) := by
    rw [q.pair, map_add]
  unfold stage Profile.event ownerPart
  simp only [key55_iff, addr_low_gen]
  by_cases h1 : D.symbol x s q.i q.b = 5 <;> by_cases h2 : D.symbol x s q.k q.c = 5
  · have a1 := (symbol_five.mp h1).2.1
    have a2 := (symbol_five.mp h2).2.1
    have hm : x (D.mark j) = 0 := by rw [hmark, a1, a2, add_zero]
    simp [ind, h1, h2, hm]
  · simp [ind, h1, h2]
  · simp [ind, h1, h2]
  · simp [ind, h1, h2]

/-- **meanC with a free lower donor.** -/
theorem meanC_free_gen (reg : D.Regular) (hh : D.Distinct) (Z : D.Family) (w : OwnerPlan Z)
    {j : J} (q : D.SinglePair j) (hpc : ¬ D.pairedChild j) (G : FreeRead (Z q.i))
    (hcode : number (Z q.i).code ≠ 0) (hlow : number (Z q.i).code < 330)
    {m : ℕ} (top : D.Top m (D.mark q.k)) (hm : D.ht q.i < m)
    (hfl : ∀ x s, x (D.mark q.i) = 0 → s q.i ≠ q.b →
      ¬ (number (Z q.i).code = 100 ∧ ((Z q.i).item x s).key = 33) → 0 ≤ w.floor q.i q.b x s)
    (b C : Bool) :
    lowC (Z q.i).code / 32 ≤
      D.stageMean j b C (!C)
        (panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b)) := by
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
  set σ : Data := ((0:F), (0:F), (Z q.i).zero != q.b)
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
  have point : ∀ x s, (Profile.single q).event 55 x s * T x s ≤
      panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b) x s := by
    intro x s
    unfold panelExcess clipSum
    by_cases he : ((Profile.single q).item x s).key = 55
    · have ev : (Profile.single q).event 55 x s = 1 := by simp [Profile.event, ind, he]
      rw [ev, one_mul, one_mul]
      obtain ⟨h1, _⟩ := (key55_iff q x s).mp he
      obtain ⟨act, _, hn⟩ := symbol_five.mp h1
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
    · have ev : (Profile.single q).event 55 x s = 0 := by simp [Profile.event, ind, he]
      rw [ev, zero_mul, zero_mul]
  refine le_trans ?_ (D.stage_mono j b C (!C) point)
  have hmean : D.stageMean j b C (!C) (fun x s => (Profile.single q).event 55 x s * T x s) =
      8 * (D.mean (fun x s => lowerG (observe G.rows x) (s ∘ G.coins)) *
        D.mean (fun x s => ownerFun q b C
          (observe ![D.mark q.k, D.value q.k q.c, D.value j b] x) (s ∘ ![q.k, j]))) := by
    unfold stageMean
    rw [show (fun x s => D.stage j b C (!C) x s * ((Profile.single q).event 55 x s * T x s)) =
        (fun x s => lowerG (observe G.rows x) (s ∘ G.coins) *
          ownerFun q b C (observe ![D.mark q.k, D.value q.k q.c, D.value j b] x) (s ∘ ![q.k, j]))
        from funext fun x => funext fun s => by
          rw [stage_e55_gen q (Z q.i) b C T x s, ownerPart_observe, mul_comm, lowerObs]]
    rw [D.mean_mul_sum reg.complete fresh inj]
  have hown : D.mean (fun x s => ownerFun q b C
      (observe ![D.mark q.k, D.value q.k q.c, D.value j b] x) (s ∘ ![q.k, j])) = 1/32 := by
    have freq := (Profile.single q).type1_freq reg hh (code_single q hpc) b C (!C) 55 (by decide)
    unfold stageMean at freq
    rw [show (fun x s => D.stage j b C (!C) x s * (Profile.single q).event 55 x s) =
        (fun x s => indG (observe G.rows x) (s ∘ G.coins) *
          ownerFun q b C (observe ![D.mark q.k, D.value q.k q.c, D.value j b] x) (s ∘ ![q.k, j]))
        from funext fun x => funext fun s => by
          have h := stage_e55_gen q (Z q.i) b C (fun _ _ => 1) x s
          simp only [mul_one] at h
          rw [h, ownerPart_observe, mul_comm, indObs]] at freq
    rw [D.mean_mul_sum reg.complete fresh inj] at freq
    have hind := (Z q.i).mean_addr reg hh σ
    rw [show (fun x s => if (Z q.i).addr x s = σ then (1:ℝ) else 0) =
        (fun x s => indG (observe G.rows x) (s ∘ G.coins))
        from funext fun x => funext fun s => indObs x s] at hind
    rw [hind] at freq
    linarith
  have hlow' : lowC (Z q.i).code / 8 ≤
      D.mean (fun x s => lowerG (observe G.rows x) (s ∘ G.coins)) := by
    have u := (Z q.i).unrestricted_C reg hh hcode ((Z q.i).zero != q.b)
    rw [show (fun x s => if (Z q.i).addr x s = ((0:F), (0:F), (Z q.i).zero != q.b) then
          tableSource (Z q.i).code ((Z q.i).read x s) else 0) =
        (fun x s => lowerG (observe G.rows x) (s ∘ G.coins))
        from funext fun x => funext fun s => lowerObs x s] at u
    linarith
  rw [hmean, hown]
  linarith

end Gen
section Instances
variable [Fintype J]

/-- A singly represented owner reads its own panel from fresh rows and three coins. -/
def freeSingle (hh : D.Distinct) {i : J} (q' : D.SinglePair i) : FreeRead (Profile.single q') where
  R := Option (Fin 4)
  U := Fin 3
  fR := inferInstance
  fU := inferInstance
  rows := D.singleRows i q'.i q'.k q'.zero q'.b q'.c
  coins := ![i, q'.i, q'.k]
  rd := fun w t => singleRead w (fun u => decide (t u = ![q'.zero, q'.b, q'.c] u))
  fresh := D.single_fresh hh (fun e => by have := q'.earlier; rw [e] at this; exact lt_irrefl _ this)
    (q'.earlier.trans q'.below) q'.below _ _ _
  low := by
    have e1 : D.ht q'.i < D.ht q'.k := q'.earlier
    have e2 : D.ht q'.k < D.ht i := q'.below
    intro k hk t
    rcases t with _ | t
    · intro l hl
      exact (D.top i q'.zero).1 l (by omega)
    · intro l hl
      exact D.pair_lower q'.b q'.c (e1.trans e2) e2 t l (by omega)
  coin_le := by
    have e1 : D.ht q'.i < D.ht q'.k := q'.earlier
    have e2 : D.ht q'.k < D.ht i := q'.below
    intro u
    fin_cases u <;> simp <;> omega
  coin_inj := by
    have e1 : D.ht q'.i < D.ht q'.k := q'.earlier
    have e2 : D.ht q'.k < D.ht i := q'.below
    intro a c hac
    have h := congrArg D.ht hac
    fin_cases a <;> fin_cases c <;> simp at h ⊢ <;> omega
  read_eq := fun x s => read_single_observe q' x s

/-- The readout of a double owner from its fresh rows and four coins. -/
theorem read_double_observe {i : J} (P : D.Doubled i) (x : Mask A) (s : J → Bool) :
    (Profile.double P).read x s =
      doubleRead (observe (D.doubleRows i P.i P.k P.l P.zero P.d P.b P.c) x)
        (fun u => decide ((s ∘ ![i, P.i, P.k, P.l]) u = ![P.zero, P.d, P.b, P.c] u)) := by
  have hv : D.value P.i (!P.d) = D.value P.i P.d + D.mark P.i := by
    rw [← D.partner P.i P.d, ← add_assoc, double_zero, zero_add]
  have hc : decide (s P.i = !P.d) = !decide (s P.i = P.d) := by
    cases P.d <;> cases s P.i <;> rfl
  have parent := P.parent
  have child := P.left
  simp [Profile.read, doublePanel, doubleRead, symbol, observe, doubleRows, singleRows, pairRows,
    adjoin, hv, hc, parent, child]
  exact ⟨by congr 1, rfl⟩

/-- A double owner reads its own panel from fresh rows and four coins. -/
def freeDouble (hh : D.Distinct) {i : J} (P : D.Doubled i) : FreeRead (Profile.double P) where
  R := Option (Option (Fin 4))
  U := Fin 4
  fR := inferInstance
  fU := inferInstance
  rows := D.doubleRows i P.i P.k P.l P.zero P.d P.b P.c
  coins := ![i, P.i, P.k, P.l]
  rd := fun w t => doubleRead w (fun u => decide (t u = ![P.zero, P.d, P.b, P.c] u))
  fresh := D.double_fresh hh P.ne P.lt P.lt' P.top P.zero P.d P.b P.c
  low := by
    have e1 : D.ht P.k < D.ht P.i := P.lt
    have e2 : D.ht P.l < D.ht P.i := P.lt'
    have e3 : D.ht P.i < D.ht i := P.top
    intro k hk t
    rcases t with _ | _ | t
    · intro l hl
      exact (D.top i P.zero).1 l (by omega)
    · intro l hl
      exact (D.top P.i P.d).1 l (by omega)
    · intro l hl
      exact D.pair_lower P.b P.c e1 e2 t l (by omega)
  coin_le := by
    have e1 : D.ht P.k < D.ht P.i := P.lt
    have e2 : D.ht P.l < D.ht P.i := P.lt'
    have e3 : D.ht P.i < D.ht i := P.top
    intro u
    fin_cases u <;> simp <;> omega
  coin_inj := by
    have e1 : D.ht P.k < D.ht P.i := P.lt
    have e2 : D.ht P.l < D.ht P.i := P.lt'
    have e3 : D.ht P.i < D.ht i := P.top
    have e4 : D.ht P.k ≠ D.ht P.l := fun e => P.ne (D.inj e)
    intro a c hac
    have h := congrArg D.ht hac
    fin_cases a <;> fin_cases c <;> simp at h ⊢ <;> omega
  read_eq := fun x s => read_double_observe P x s

end Instances

section Fields
variable [Fintype J]

/-- The `meanC` field of `MeanBounds` at an owner with a free singly represented lower donor,
for every bonus `α ≤ 64`. -/
theorem meanC_free_single (reg : D.Regular) (hh : D.Distinct) (Z : D.Family) (w : OwnerPlan Z)
    {j : J} (q : D.SinglePair j) (hpc : ¬ D.pairedChild j) (q' : D.SinglePair q.i)
    (hZi : Z q.i = .single q') {m : ℕ} (top : D.Top m (D.mark q.k)) (hm : D.ht q.i < m)
    (hfl : ∀ x s, x (D.mark q.i) = 0 → s q.i ≠ q.b →
      ¬ (number (Z q.i).code = 100 ∧ ((Z q.i).item x s).key = 33) → 0 ≤ w.floor q.i q.b x s)
    (hα : (w.numbers j).α ≤ 64) (b C : Bool) :
    (w.numbers j).takeC ≤
      D.stageMean j b C (!C)
        (panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b)) := by
  have G : FreeRead (Z q.i) := hZi ▸ freeSingle hh q'
  have hcode : number (Z q.i).code ≠ 0 := by rw [hZi]; exact code_single_ne q'
  have hlow : number (Z q.i).code < 330 := by rw [hZi]; exact code_single_lt q'
  have h := meanC_free_gen reg hh Z w q hpc G hcode hlow top hm hfl b C
  have hl : (1:ℝ)/4 ≤ lowC (Z q.i).code := by
    unfold lowC
    split_ifs <;> norm_num
  unfold Totals.takeC
  linarith

/-- The `meanC` field at an owner with a free doubly represented lower donor of layout `31x` or
`32x`, for every bonus `α ≤ 128` (`E(S | J_C) ≥ 3/8`). -/
theorem meanC_free_double (reg : D.Regular) (hh : D.Distinct) (Z : D.Family) (w : OwnerPlan Z)
    {j : J} (q : D.SinglePair j) (hpc : ¬ D.pairedChild j) (P : D.Doubled q.i)
    (hZi : Z q.i = .double P) (hlow : number (Z q.i).code < 330)
    {m : ℕ} (top : D.Top m (D.mark q.k)) (hm : D.ht q.i < m)
    (hfl : ∀ x s, x (D.mark q.i) = 0 → s q.i ≠ q.b →
      ¬ (number (Z q.i).code = 100 ∧ ((Z q.i).item x s).key = 33) → 0 ≤ w.floor q.i q.b x s)
    (hα : (w.numbers j).α ≤ 128) (b C : Bool) :
    (w.numbers j).takeC ≤
      D.stageMean j b C (!C)
        (panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b)) := by
  have G : FreeRead (Z q.i) := hZi ▸ freeDouble hh P
  have h300 : 300 ≤ number (Z q.i).code := by rw [hZi]; exact code_double P
  have hcode : number (Z q.i).code ≠ 0 := by omega
  have h := meanC_free_gen reg hh Z w q hpc G hcode hlow top hm hfl b C
  have hl : lowC (Z q.i).code = 3/8 := by
    unfold lowC
    rw [ite_eq_right (by omega)]
  rw [hl] at h
  unfold Totals.takeC
  linarith

end Fields

end Reservations.Selection.System
