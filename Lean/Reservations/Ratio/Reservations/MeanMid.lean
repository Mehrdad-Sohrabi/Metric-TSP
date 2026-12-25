import Reservations.MeanLowerAll

/-!
# (donor:means) with the upper mark between the lower panel and the lower slot

Manuscript Draft 7568–7574, 7629–7630 ("For `l>m` ... On `J_C` different tops leave the lower donor
unrestricted") and 7639–7644 (paired donors of distinct tops: "The lower panel is unrestricted").
Notation as in `CaseSplit`: `q.i` is the lower donor (slot `a`, index `l = ht q.i`), `q.k` the upper
donor, `h_i = mark q.k` with top `m`, and `h_a = mark q.i` the lower donor's mark.

The proof of the case `l < m` (`MeanLower33`, `MeanLowerAll`) uses `l < m` only to show that the
rows of the lower donor's own panel, `h_i`, the upper slot `p` and the owner's slot are fresh. Here:

* `fresh_mid`: if the lower panel is its own slot `a` (top `l`) adjoined to fresh rows below `m`,
  and `m < l`, the same family is still fresh (pivots `j`, `i`, `l`, `m` from the top down);
* `meanC_rows_free`, `meanB_rows_free`: the bounds `E(S | J_C) ≥ lowC` (`1/4` at type 1, `3/8` at
  types 2 and 3) and `E(S | J_B) ≥ 7/32` for every represented lower layout, from that freshness;
* `freeSingleAt`, `freeDoubleAt`, `fresh_mid_single`, `fresh_mid_double`: the freshness when
  `top(h_a) < m < l`, i.e. when the lower donor's mark has its top below the upper donor's mark;
* `meanBounds_mid_single`, `meanBounds_mid_double`: both fields of `MeanBounds` at such an owner,
  for `α ≤ 64` (single lower donor) or `α ≤ 128` (double lower donor) and `β ≤ 56`;
* `meanBounds_free_or_mid`: the fields at every type-one owner with `l < m`, or with `m < l`,
  a represented lower donor and `top(h_a) < m`.

Since `m ≤ l` forces `top(r) = l` for `m < l` (case `l = k`) and `top(r) < l` for `m = l`, this
covers, within `m ≤ l`, exactly the sub-cases "different mark tops, `h_i` higher" with a
represented lower donor, whatever `n` and the pairing.
-/

noncomputable section
namespace Reservations.Selection.System
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}

theorem below_of_top_lt {a : A} {k N : ℕ} (t : D.Top k a) (hk : k < N) : D.Below N a :=
  fun l hl => t.1 l (by omega)

/-- **Freshness with the upper mark between the lower panel and the lower slot.** The rows `r₀`
lie below `m`, the lower slot `a` has top `l > m`, the upper mark `h₀` has top `m`, and the upper
slot and owner slot have tops `k₁ < k₂` above `l`. -/
theorem fresh_mid {R₀ : Type} [Fintype R₀] {r₀ : R₀ → A} (h : D.Fresh r₀) {a h₀ a₁ a₂ : A}
    {m l k₁ k₂ : ℕ} (ta : D.Top l a) (t₀ : D.Top m h₀) (t₁ : D.Top k₁ a₁) (t₂ : D.Top k₂ a₂)
    (hml : m < l) (hl1 : l < k₁) (h12 : k₁ < k₂) (n₂ : k₂ < D.n)
    (low : ∀ i, D.Below m (r₀ i)) :
    D.Fresh (Sum.elim (adjoin a r₀) ![h₀, a₁, a₂]) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro u hu
    change (∑ i, u i • Sum.elim (adjoin a r₀) ![h₀, a₁, a₂] i) = 0 at hu
    rw [Fintype.sum_sum_type, Fintype.sum_option, Fin.sum_univ_three] at hu
    simp only [Sum.elim_inl, Sum.elim_inr, adjoin, Option.elim, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at hu
    have ha2 : D.test k₂ a = 0 := ta.1 k₂ (by omega)
    have ha1 : D.test k₁ a = 0 := ta.1 k₁ (by omega)
    have hr2 : ∀ i, D.test k₂ (r₀ i) = 0 := fun i => low i k₂ (by omega)
    have hr1 : ∀ i, D.test k₁ (r₀ i) = 0 := fun i => low i k₁ (by omega)
    have hrl : ∀ i, D.test l (r₀ i) = 0 := fun i => low i l (by omega)
    have hrm : ∀ i, D.test m (r₀ i) = 0 := fun i => low i m le_rfl
    have h02 : D.test k₂ h₀ = 0 := t₀.1 k₂ (by omega)
    have h01 : D.test k₁ h₀ = 0 := t₀.1 k₁ (by omega)
    have h0l : D.test l h₀ = 0 := t₀.1 l (by omega)
    have h12' : D.test k₂ a₁ = 0 := t₁.1 k₂ (by omega)
    have e2 : u (Sum.inr 2) = 0 := by
      have e := congrArg (D.test k₂) hu
      simpa [map_add, map_sum, map_smul, ha2, hr2, h02, h12', t₂.2] using e
    have e1 : u (Sum.inr 1) = 0 := by
      have e := congrArg (D.test k₁) hu
      simpa [map_add, map_sum, map_smul, ha1, hr1, h01, t₁.2, e2] using e
    have ea : u (Sum.inl none) = 0 := by
      have e := congrArg (D.test l) hu
      simpa [map_add, map_sum, map_smul, ta.2, hrl, h0l, e1, e2] using e
    have e0 : u (Sum.inr 0) = 0 := by
      have e := congrArg (D.test m) hu
      simpa [map_add, map_sum, map_smul, hrm, t₀.2, ea, e1, e2] using e
    rw [ea, e0, e1, e2] at hu
    simp only [zero_smul, zero_add, add_zero] at hu
    have hl : (fun i => u (Sum.inl (some i))) = 0 := h.inj (hu.trans (map_zero _).symm)
    funext i
    rcases i with (_ | i) | i
    · exact ea
    · exact congrFun hl i
    · fin_cases i
      · exact e0
      · exact e1
      · exact e2
  · rintro ((_ | i) | i)
    · exact below_of_top_lt ta (by omega)
    · exact h.bounded i
    · fin_cases i
      · exact below_of_top_lt t₀ (by omega)
      · exact below_of_top_lt t₁ (by omega)
      · exact below_of_top_lt t₂ (by omega)


section Gen
variable [Fintype J]

theorem inj_owner_coins {j : J} (q : D.SinglePair j) {p : D.Profile q.i} (G : FreeRead p) :
    Function.Injective (Sum.elim G.coins ![q.k, j]) := by
  have e3 : D.ht q.i < D.ht q.k := q.earlier
  have e4 : D.ht q.k < D.ht j := q.below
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

/-- **meanC from freshness**: `E(S | J_C) ≥ lowC` for every represented lower donor whose panel rows
are fresh together with `h_i`, `p` and the owner's slot. -/
theorem meanC_rows_free (reg : D.Regular) (hh : D.Distinct) (Z : D.Family) (w : OwnerPlan Z)
    {j : J} (q : D.SinglePair j) (hpc : ¬ D.pairedChild j) (G : FreeRead (Z q.i))
    (hcode : number (Z q.i).code ≠ 0) (b C : Bool)
    (fresh : D.Fresh (Sum.elim G.rows ![D.mark q.k, D.value q.k q.c, D.value j b]))
    (hfl : ∀ x s, x (D.mark q.i) = 0 → s q.i ≠ q.b →
      ¬ (number (Z q.i).code = 100 ∧ ((Z q.i).item x s).key = 33) → 0 ≤ w.floor q.i q.b x s) :
    lowC (Z q.i).code / 32 ≤
      D.stageMean j b C (!C)
        (panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b)) := by
  have e3 : D.ht q.i < D.ht q.k := q.earlier
  have e4 : D.ht q.k < D.ht j := q.below
  have hji : j ≠ q.i := fun e => by have := congrArg D.ht e; omega
  have inj := inj_owner_coins q G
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
      have hsrc := src_ge_table_all Z w hji act hn blind (hfl x s act hn)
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

/-- **meanB from freshness**: `E(S | J_B) ≥ 7/32` for every represented lower donor whose panel
rows are fresh together with `h_i`, `p` and the owner's slot. -/
theorem meanB_rows_free (reg : D.Regular) (hh : D.Distinct) (Z : D.Family) (w : OwnerPlan Z)
    {j : J} (q : D.SinglePair j) (hpc : ¬ D.pairedChild j) (G : FreeRead (Z q.i))
    (hcode : number (Z q.i).code ≠ 0) (b C : Bool)
    (fresh : D.Fresh (Sum.elim G.rows ![D.mark q.k, D.value q.k q.c, D.value j b]))
    (hfl : ∀ x s, x (D.mark q.i) = 0 → s q.i ≠ q.b →
      ¬ (number (Z q.i).code = 100 ∧ ((Z q.i).item x s).key = 33) → 0 ≤ w.floor q.i q.b x s) :
    (7/32 : ℝ) / 32 ≤
      D.stageMean j b C false
        (panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b)) := by
  have e3 : D.ht q.i < D.ht q.k := q.earlier
  have e4 : D.ht q.k < D.ht j := q.below
  have hji : j ≠ q.i := fun e => by have := congrArg D.ht e; omega
  have inj := inj_owner_coins q G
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
      have hsrc := src_ge_table_all Z w hji act hn blind (hfl x s act hn)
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

end Gen

section Instances
variable [Fintype J]

/-- The free readout of a singly represented owner, at `Z i`. -/
def freeSingleAt (hh : D.Distinct) {Z : D.Family} {i : J} {q' : D.SinglePair i}
    (hZ : Z i = .single q') : FreeRead (Z i) where
  R := Option (Fin 4)
  U := Fin 3
  fR := inferInstance
  fU := inferInstance
  rows := D.singleRows i q'.i q'.k q'.zero q'.b q'.c
  coins := ![i, q'.i, q'.k]
  rd := fun w t => singleRead w (fun u => decide (t u = ![q'.zero, q'.b, q'.c] u))
  fresh := (freeSingle hh q').fresh
  low := (freeSingle hh q').low
  coin_le := (freeSingle hh q').coin_le
  coin_inj := (freeSingle hh q').coin_inj
  read_eq := fun x s => by rw [hZ]; exact read_single_observe q' x s

/-- The free readout of a doubly represented owner, at `Z i`. -/
def freeDoubleAt (hh : D.Distinct) {Z : D.Family} {i : J} {P : D.Doubled i}
    (hZ : Z i = .double P) : FreeRead (Z i) where
  R := Option (Option (Fin 4))
  U := Fin 4
  fR := inferInstance
  fU := inferInstance
  rows := D.doubleRows i P.i P.k P.l P.zero P.d P.b P.c
  coins := ![i, P.i, P.k, P.l]
  rd := fun w t => doubleRead w (fun u => decide (t u = ![P.zero, P.d, P.b, P.c] u))
  fresh := (freeDouble hh P).fresh
  low := (freeDouble hh P).low
  coin_le := (freeDouble hh P).coin_le
  coin_inj := (freeDouble hh P).coin_inj
  read_eq := fun x s => by rw [hZ]; exact read_double_observe P x s

/-- Freshness at a single lower donor whose mark has its top below `m < l`. -/
theorem fresh_mid_single (hh : D.Distinct) {Z : D.Family} {j : J} (q : D.SinglePair j)
    {q' : D.SinglePair q.i} (hZ : Z q.i = .single q') {m : ℕ} (top : D.Top m (D.mark q.k))
    (hml : m < D.ht q.i) (ha : D.ht q'.k < m) (b : Bool) :
    D.Fresh (Sum.elim (freeSingleAt hh hZ).rows ![D.mark q.k, D.value q.k q.c, D.value j b]) := by
  have e1 : D.ht q'.i < D.ht q'.k := q'.earlier
  have e3 : D.ht q.i < D.ht q.k := q.earlier
  have e4 : D.ht q.k < D.ht j := q.below
  have ne : q'.i ≠ q'.k := fun e => by rw [e] at e1; exact lt_irrefl _ e1
  exact D.fresh_mid (D.pair_fresh hh ne q'.b q'.c) (D.top q.i q'.zero) top (D.top q.k q.c)
    (D.top j b) hml e3 e4 (D.bound j) (D.pair_lower q'.b q'.c (by omega) ha)

/-- Freshness at a double lower donor whose mark has its top below `m < l`. -/
theorem fresh_mid_double (hh : D.Distinct) {Z : D.Family} {j : J} (q : D.SinglePair j)
    {P : D.Doubled q.i} (hZ : Z q.i = .double P) {m : ℕ} (top : D.Top m (D.mark q.k))
    (hml : m < D.ht q.i) (ha : D.ht P.i < m) (b : Bool) :
    D.Fresh (Sum.elim (freeDoubleAt hh hZ).rows ![D.mark q.k, D.value q.k q.c, D.value j b]) := by
  have e3 : D.ht q.i < D.ht q.k := q.earlier
  have e4 : D.ht q.k < D.ht j := q.below
  have k1 : D.ht P.k < D.ht P.i := P.lt
  have k2 : D.ht P.l < D.ht P.i := P.lt'
  have low : ∀ t, D.Below m (D.singleRows P.i P.k P.l P.d P.b P.c t) := by
    intro t
    rcases t with _ | t
    · exact below_of_top_lt (D.top P.i P.d) ha
    · exact D.pair_lower P.b P.c (by omega) (by omega) t
  exact D.fresh_mid (D.single_fresh hh P.ne P.lt P.lt' P.d P.b P.c) (D.top q.i P.zero) top
    (D.top q.k q.c) (D.top j b) hml e3 e4 (D.bound j) low

end Instances

section Fields
variable [Fintype J]

/-- **Both mean bounds at a single lower donor with `top(h_a) < m < l`**, for `α ≤ 64`, `β ≤ 56`. -/
theorem meanBounds_mid_single (reg : D.Regular) (hh : D.Distinct) (Z : D.Family) (w : OwnerPlan Z)
    {j : J} (q : D.SinglePair j) (hpc : ¬ D.pairedChild j) {q' : D.SinglePair q.i}
    (hZ : Z q.i = .single q') {m : ℕ} (top : D.Top m (D.mark q.k)) (hml : m < D.ht q.i)
    (ha : D.ht q'.k < m) (hα : (w.numbers j).α ≤ 64) (hβ : (w.numbers j).β ≤ 56) (b C : Bool) :
    (w.numbers j).takeC ≤
        D.stageMean j b C (!C)
          (panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b)) ∧
      (w.numbers j).takeB ≤
        D.stageMean j b C false
          (panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b)) := by
  have hcode : number (Z q.i).code ≠ 0 := by rw [hZ]; exact code_single_ne q'
  have fr := fresh_mid_single hh q hZ top hml ha b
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

/-- **Both mean bounds at a double lower donor with `top(h_a) < m < l`** (layouts `31x`, `32x`,
`33x`), for `α ≤ 128`, `β ≤ 56`. -/
theorem meanBounds_mid_double (reg : D.Regular) (hh : D.Distinct) (Z : D.Family) (w : OwnerPlan Z)
    {j : J} (q : D.SinglePair j) (hpc : ¬ D.pairedChild j) {P : D.Doubled q.i}
    (hZ : Z q.i = .double P) {m : ℕ} (top : D.Top m (D.mark q.k)) (hml : m < D.ht q.i)
    (ha : D.ht P.i < m) (hα : (w.numbers j).α ≤ 128) (hβ : (w.numbers j).β ≤ 56) (b C : Bool) :
    (w.numbers j).takeC ≤
        D.stageMean j b C (!C)
          (panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b)) ∧
      (w.numbers j).takeB ≤
        D.stageMean j b C false
          (panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b)) := by
  have h300 : 300 ≤ number (Z q.i).code := by rw [hZ]; exact code_double P
  have hcode : number (Z q.i).code ≠ 0 := by omega
  have fr := fresh_mid_double hh q hZ top hml ha b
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

/-- The top of a represented lower donor's mark: `ht q'.k` for a single, `ht P.i` for a double. -/
def lowerTop {i : J} : D.Profile i → ℕ
  | .empty _ => 0
  | .single q' => D.ht q'.k
  | .double P => D.ht P.i

/-- **Both mean bounds at every type-one owner with a free lower donor**: either `l < m` (any
lower profile; needs readable at type zero), or `m < l` with a represented lower donor whose mark
has its top below `m`. For `α ≤ 64`, `β ≤ 56`. -/
theorem meanBounds_free_or_mid (reg : D.Regular) (hh : D.Distinct) (Z : D.Family)
    (w : OwnerPlan Z) (hw : NeedsReadable w) {j : J} (q : D.SinglePair j)
    (hpc : ¬ D.pairedChild j) {m : ℕ} (top : D.Top m (D.mark q.k))
    (hcase : D.ht q.i < m ∨
      (m < D.ht q.i ∧ number (Z q.i).code ≠ 0 ∧ lowerTop (Z q.i) < m))
    (hα : (w.numbers j).α ≤ 64) (hβ : (w.numbers j).β ≤ 56) (b C : Bool) :
    (w.numbers j).takeC ≤
        D.stageMean j b C (!C)
          (panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b)) ∧
      (w.numbers j).takeB ≤
        D.stageMean j b C false
          (panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b)) := by
  rcases hcase with hlt | ⟨hml, hcode, ha⟩
  · exact meanBounds_lower_free reg hh Z w hw q hpc top hlt hα hβ b C
  · cases hp : Z q.i with
    | empty no =>
      rw [hp] at hcode
      exact absurd rfl hcode
    | single q' =>
      rw [hp] at ha
      exact meanBounds_mid_single reg hh Z w q hpc hp top hml ha hα hβ b C
    | double P =>
      rw [hp] at ha
      exact meanBounds_mid_double reg hh Z w q hpc hp top hml ha (by linarith) hβ b C

end Fields

end Reservations.Selection.System
