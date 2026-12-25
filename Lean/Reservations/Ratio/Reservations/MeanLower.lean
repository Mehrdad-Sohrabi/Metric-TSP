import Reservations.JointLaw

/-!
# meanC when the lower donor is unrestricted

Manuscript Draft 7614–7620 ("For `n=0, l<m`, the lower donor is unrestricted by fresh pivots at
`m, i`, giving `1/4, 7/32` on `J_C, J_B`"). In Lean names: the owner `j` has the single pair
`q` (`mark j = value q.i q.b + value q.k q.c`, `q.i` the lower donor, `q.k` the upper donor). If the
mark of the upper donor has its top `m` above the lower donor's index, the rows of the lower
donor's own panel, the upper donor's mark and slot, and the owner's slot are fresh
(`fresh_sum3`), so the lower donor's panel is independent of the owner's stage and of the event
`J_C` given the lower donor's own datum (`mean_mul_sum`). Its table source then has the
unrestricted own-C mean of `DonorLaw.lean`, and the plan's lower source dominates the table
source (`src_ge_table`). Hence (`meanC_lower_free`)
`E(S | J_C) ≥ 1/4` (lower donor of type 1) or `3/8` (type 2), i.e. the stage mean of the
type-one owner's excess on its exempt panel `J_C` is at least `lowC/32`.
-/

noncomputable section
namespace Reservations.Selection.System
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}

theorem lookup_key (xs : List Cell) (k : ℕ) : (lookup xs k).key = k := by
  unfold lookup
  split_ifs with h
  · exact h.choose_spec.2
  · rfl

theorem digit_c00 : ∀ (a h : F) (s : Bool), digit a h s = 5 ↔ h = 0 ∧ a = 0 ∧ s = false := by
  decide

/-- The symbol of a slot is `c00` exactly when it is active, in C, and negative. -/
theorem symbol_five {x : Mask A} {s : J → Bool} {i : J} {b : Bool} :
    D.symbol x s i b = 5 ↔ x (D.mark i) = 0 ∧ x (D.value i b) = 0 ∧ s i ≠ b := by
  unfold symbol
  rw [digit_c00]
  simp only [decide_eq_false_iff_not]

/-- The key of a single owner's own panel is `55` exactly when both lower symbols are `c00`. -/
theorem key55_iff {j : J} (q : D.SinglePair j) (x : Mask A) (s : J → Bool) :
    ((Profile.single q).item x s).key = 55 ↔
      D.symbol x s q.i q.b = 5 ∧ D.symbol x s q.k q.c = 5 := by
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

/-- The own datum of the lower donor on `J_C`. -/
def lowDatum {i : J} (q' : D.SinglePair i) (b : Bool) : Data := ((0:F), (0:F), q'.zero != b)

/-- The lower symbol is `c00` exactly when the lower donor's own datum is `lowDatum`. -/
theorem addr_low_iff {i : J} (q' : D.SinglePair i) (b : Bool) (x : Mask A) (s : J → Bool) :
    (Profile.single q').addr x s = lowDatum q' b ↔ D.symbol x s i b = 5 := by
  rw [symbol_five, Profile.addr_val]
  simp only [lowDatum, Profile.zero, Prod.mk.injEq]
  by_cases hm : x (D.mark i) = 0
  · have hv : x (D.value i q'.zero) = x (D.value i b) := active_bit q'.zero b hm
    rw [hv]
    simp only [hm, true_and]
    clear hv
    rcases Bool.eq_false_or_eq_true q'.zero with hz | hz <;>
    rcases Bool.eq_false_or_eq_true b with hb | hb <;>
    rcases Bool.eq_false_or_eq_true (s i) with hc | hc <;> simp [hz, hb, hc]
  · simp [hm]


section Main
variable [Fintype J]

/-- The owner part of the stage and of `J_C`: its own bit and coin, and the upper symbol. -/
def ownerPart {j : J} (q : D.SinglePair j) (b C : Bool) : Draw J A := fun x s =>
  ind (decide (x (D.value j b) = 0) = C ∧ decide (s j = b) = !C ∧ D.symbol x s q.k q.c = 5)

/-- On the stage, `J_C` splits into the owner part and the lower donor's own datum. -/
theorem stage_e55_split {j : J} (q : D.SinglePair j) (q' : D.SinglePair q.i) (b C : Bool)
    (T : Draw J A) (x : Mask A) (s : J → Bool) :
    D.stage j b C (!C) x s * ((Profile.single q).event 55 x s * T x s) =
      ownerPart q b C x s *
        (if (Profile.single q').addr x s = lowDatum q' q.b then T x s else 0) := by
  have hmark : x (D.mark j) = x (D.value q.i q.b) + x (D.value q.k q.c) := by
    rw [q.pair, map_add]
  unfold stage Profile.event ownerPart
  simp only [key55_iff, addr_low_iff]
  by_cases h1 : D.symbol x s q.i q.b = 5 <;> by_cases h2 : D.symbol x s q.k q.c = 5
  · have a1 := (symbol_five.mp h1).2.1
    have a2 := (symbol_five.mp h2).2.1
    have hm : x (D.mark j) = 0 := by rw [hmark, a1, a2, add_zero]
    simp [ind, h1, h2, hm]
  · simp [ind, h1, h2]
  · simp [ind, h1, h2]
  · simp [ind, h1, h2]

/-- The owner part as a function of three rows and two coins. -/
def ownerFun {j : J} (q : D.SinglePair j) (b C : Bool) (w : Fin 3 → F) (t : Fin 2 → Bool) : ℝ :=
  ind (decide (w 2 = 0) = C ∧ decide (t 1 = b) = !C ∧ digit (w 1) (w 0) (decide (t 0 = q.c)) = 5)

theorem ownerPart_observe {j : J} (q : D.SinglePair j) (b C : Bool) (x : Mask A) (s : J → Bool) :
    ownerPart q b C x s =
      ownerFun q b C (observe ![D.mark q.k, D.value q.k q.c, D.value j b] x) (s ∘ ![q.k, j]) := rfl

/-- The readout of a single owner from its fresh rows and its three coins. -/
theorem read_single_observe {i : J} (q' : D.SinglePair i) (x : Mask A) (s : J → Bool) :
    (Profile.single q').read x s =
      singleRead (observe (D.singleRows i q'.i q'.k q'.zero q'.b q'.c) x)
        (fun u => decide ((s ∘ ![i, q'.i, q'.k]) u = ![q'.zero, q'.b, q'.c] u)) := by
  have eq := q'.pair
  simp [Profile.read, singlePanel, singleRead, symbol, observe, singleRows, pairRows, adjoin, eq]
  exact ⟨by congr 1, rfl⟩

/-- The lower donor part as a function of its fresh rows and coins. -/
def lowerFun {i : J} (q' : D.SinglePair i) (b : Bool) (w : Option (Fin 4) → F) (t : Fin 3 → Bool) :
    ℝ :=
  let o := singleRead w (fun u => decide (t u = ![q'.zero, q'.b, q'.c] u))
  if (encode o).1 = lowDatum q' b then tableSource (Profile.single q').code o else 0

theorem lowerPart_observe {i : J} (q' : D.SinglePair i) (b : Bool) (x : Mask A) (s : J → Bool) :
    (if (Profile.single q').addr x s = lowDatum q' b then
        tableSource (Profile.single q').code ((Profile.single q').read x s) else 0) =
      lowerFun q' b (observe (D.singleRows i q'.i q'.k q'.zero q'.b q'.c) x) (s ∘ ![i, q'.i, q'.k]) := by
  unfold lowerFun Profile.addr
  rw [read_single_observe]

/-- An own datum has probability `1/8`. -/
theorem Profile.mean_addr {j : J} (p : D.Profile j) (reg : D.Regular) (hh : D.Distinct) (u : Data) :
    D.mean (fun x s => if p.addr x s = u then (1:ℝ) else 0) = 1/8 := by
  have h := p.average_price reg hh (fun o => if (encode o).1 = u then (1:ℝ) else 0)
  rw [average_at_data] at h
  simp only [mul_one] at h
  rw [← Nat.cast_sum, (actual_checked _).keys_paid u] at h
  have hc : (0:ℝ) < (assignmentCount (number p.code) : ℝ) := by
    unfold assignmentCount
    split_ifs <;> norm_num
  have e : (fun x s => if p.addr x s = u then (1:ℝ) else 0) =
      (fun x s => (fun o => if (encode o).1 = u then (1:ℝ) else 0) (p.read x s)) := rfl
  rw [e, h]
  field_simp

end Main

section Final
variable [Fintype J]

/-- The rows of the lower donor's panel, then the upper donor's mark and slot and the owner's slot,
are fresh when the upper donor's mark has its top `m` above the lower donor. -/
theorem fresh_lower (hh : D.Distinct) {j : J} (q : D.SinglePair j) (q' : D.SinglePair q.i)
    {m : ℕ} (top : D.Top m (D.mark q.k)) (hm : D.ht q.i < m) (b : Bool) :
    D.Fresh (Sum.elim (D.singleRows q.i q'.i q'.k q'.zero q'.b q'.c)
      ![D.mark q.k, D.value q.k q.c, D.value j b]) := by
  have e1 : D.ht q'.i < D.ht q'.k := q'.earlier
  have e2 : D.ht q'.k < D.ht q.i := q'.below
  have e3 : D.ht q.i < D.ht q.k := q.earlier
  have e4 : D.ht q.k < D.ht j := q.below
  have ne : q'.i ≠ q'.k := fun e => by rw [e] at e1; exact lt_irrefl _ e1
  have fr := D.single_fresh hh ne (e1.trans e2) e2 q'.zero q'.b q'.c
  have low1 : ∀ k, D.ht q.i < k →
      ∀ t, D.Below k (D.singleRows q.i q'.i q'.k q'.zero q'.b q'.c t) := by
    intro k hk t
    rcases t with _ | t
    · intro l hl
      exact (D.top q.i q'.zero).1 l (by omega)
    · intro l hl
      exact D.pair_lower q'.b q'.c (e1.trans e2) e2 t l (by omega)
  have nm : m < D.n := by
    by_contra h
    push Not at h
    have h0 := D.mark_below q.k m h
    rw [top.2] at h0
    exact one_ne_zero h0
  apply D.fresh_sum3 fr top (D.top q.k q.c) (D.top j b) nm (D.bound q.k) (D.bound j)
    (low1 m hm) (low1 _ e3) (low1 _ (e3.trans e4))
  · intro l hl
    exact D.mark_lower q.k l hl
  · intro l hl
    exact D.mark_lower q.k l (by omega)
  · intro l hl
    exact (D.top q.k q.c).1 l (by omega)

/-- The five coin owners are distinct. -/
theorem inj_lower {j : J} (q : D.SinglePair j) (q' : D.SinglePair q.i) :
    Function.Injective (Sum.elim ![q.i, q'.i, q'.k] ![q.k, j]) := by
  have e1 : D.ht q'.i < D.ht q'.k := q'.earlier
  have e2 : D.ht q'.k < D.ht q.i := q'.below
  have e3 : D.ht q.i < D.ht q.k := q.earlier
  have e4 : D.ht q.k < D.ht j := q.below
  intro a c hac
  have h := congrArg D.ht hac
  rcases a with a | a <;> rcases c with c | c <;> fin_cases a <;> fin_cases c <;>
    simp at h ⊢ <;> omega

theorem code_single_ne {i : J} (q' : D.SinglePair i) : number (Profile.single q').code ≠ 0 := by
  unfold Profile.code
  split_ifs <;> simp [number]

theorem code_single_lt {i : J} (q' : D.SinglePair i) : number (Profile.single q').code < 330 := by
  unfold Profile.code
  split_ifs <;> simp [number]

/-- The indicator of the lower donor's own datum, from its rows and coins. -/
def lowerInd {i : J} (q' : D.SinglePair i) (b : Bool) (w : Option (Fin 4) → F) (t : Fin 3 → Bool) :
    ℝ :=
  if (encode (singleRead w (fun u => decide (t u = ![q'.zero, q'.b, q'.c] u)))).1 = lowDatum q' b
  then 1 else 0

theorem lowerInd_observe {i : J} (q' : D.SinglePair i) (b : Bool) (x : Mask A) (s : J → Bool) :
    (if (Profile.single q').addr x s = lowDatum q' b then (1:ℝ) else 0) =
      lowerInd q' b (observe (D.singleRows i q'.i q'.k q'.zero q'.b q'.c) x) (s ∘ ![i, q'.i, q'.k]) := by
  unfold lowerInd Profile.addr
  rw [read_single_observe]

/-- **meanC with an unrestricted lower donor** (Draft 7614–7620). For a type-one owner `j` whose
lower donor `q.i` is singly represented (layouts `100`, `200`), if the upper donor's mark has its
top above the lower donor and the plan's floor at the lower donor's active negative slot is
nonnegative (off the type-one key-33 panel, where the source is one),
then on `J_C` the excess has stage mean at least `lowC/32`: `E(S | J_C) ≥ 1/4` at a type-one lower
donor and `3/8` at type two. -/
theorem meanC_lower_free (reg : D.Regular) (hh : D.Distinct) (Z : D.Family) (w : OwnerPlan Z)
    {j : J} (q : D.SinglePair j) (hpc : ¬ D.pairedChild j) (q' : D.SinglePair q.i)
    (hZi : Z q.i = .single q') {m : ℕ} (top : D.Top m (D.mark q.k)) (hm : D.ht q.i < m)
    (hfl : ∀ x s, x (D.mark q.i) = 0 → s q.i ≠ q.b →
      ¬ (number (Z q.i).code = 100 ∧ ((Z q.i).item x s).key = 33) → 0 ≤ w.floor q.i q.b x s)
    (b C : Bool) :
    lowC (Profile.single q').code / 32 ≤
      D.stageMean j b C (!C)
        (panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b)) := by
  have e1 : D.ht q'.i < D.ht q'.k := q'.earlier
  have e2 : D.ht q'.k < D.ht q.i := q'.below
  have e3 : D.ht q.i < D.ht q.k := q.earlier
  have e4 : D.ht q.k < D.ht j := q.below
  have hji : j ≠ q.i := fun e => by have := congrArg D.ht e; omega
  have hji' : j ≠ q'.i := fun e => by have := congrArg D.ht e; omega
  have hjk' : j ≠ q'.k := fun e => by have := congrArg D.ht e; omega
  have fresh := fresh_lower hh q q' top hm b
  have inj := inj_lower q q'
  let T : Draw J A := fun x s =>
    tableSource (Profile.single q').code ((Profile.single q').read x s)
  -- the excess dominates the table source of the lower donor on `J_C`
  have point : ∀ x s, (Profile.single q).event 55 x s * T x s ≤
      panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b) x s := by
    intro x s
    unfold panelExcess clipSum
    by_cases he : ((Profile.single q).item x s).key = 55
    · have ev : (Profile.single q).event 55 x s = 1 := by simp [Profile.event, ind, he]
      rw [ev, one_mul, one_mul]
      obtain ⟨h1, _⟩ := (key55_iff q x s).mp he
      obtain ⟨act, _, hn⟩ := symbol_five.mp h1
      have hlow : number (Z q.i).code < 330 := by rw [hZi]; exact code_single_lt q'
      have hco : flip j s ∘ ![q.i, q'.i, q'.k] = s ∘ ![q.i, q'.i, q'.k] := by
        funext u
        fin_cases u <;> simp [flip, hji.symm, hji'.symm, hjk'.symm]
      have blind : (Z q.i).read x (flip j s) = (Z q.i).read x s := by
        rw [hZi, read_single_observe, read_single_observe, hco]
      have hn' : flip j s q.i ≠ q.b := by
        simp only [flip, ite_eq_right hji.symm]
        exact hn
      have hsrc := src_ge_table Z w hji act hn hlow blind (hfl x s act hn) (hfl x (flip j s) act hn')
      rw [hZi] at hsrc
      have r0 := (w.src_range j q.k q.c x s).1
      have r1 := (w.src_range j q.i q.b x s).2
      exact hsrc.trans (le_min r1 (by linarith))
    · have ev : (Profile.single q).event 55 x s = 0 := by simp [Profile.event, ind, he]
      rw [ev, zero_mul, zero_mul]
  refine le_trans ?_ (D.stage_mono j b C (!C) point)
  -- factorisation on the stage
  have split : ∀ x s, D.stage j b C (!C) x s * ((Profile.single q).event 55 x s * T x s) =
      lowerFun q' q.b (observe (D.singleRows q.i q'.i q'.k q'.zero q'.b q'.c) x)
          (s ∘ ![q.i, q'.i, q'.k]) *
        ownerFun q b C (observe ![D.mark q.k, D.value q.k q.c, D.value j b] x) (s ∘ ![q.k, j]) := by
    intro x s
    rw [stage_e55_split q q' b C T x s, ownerPart_observe, mul_comm]
    congr 1
    exact lowerPart_observe q' q.b x s
  have hmean : D.stageMean j b C (!C) (fun x s => (Profile.single q).event 55 x s * T x s) =
      8 * (D.mean (fun x s => lowerFun q' q.b
              (observe (D.singleRows q.i q'.i q'.k q'.zero q'.b q'.c) x) (s ∘ ![q.i, q'.i, q'.k])) *
            D.mean (fun x s => ownerFun q b C
              (observe ![D.mark q.k, D.value q.k q.c, D.value j b] x) (s ∘ ![q.k, j]))) := by
    unfold stageMean
    rw [show (fun x s => D.stage j b C (!C) x s * ((Profile.single q).event 55 x s * T x s)) =
        (fun x s => lowerFun q' q.b (observe (D.singleRows q.i q'.i q'.k q'.zero q'.b q'.c) x)
          (s ∘ ![q.i, q'.i, q'.k]) *
          ownerFun q b C (observe ![D.mark q.k, D.value q.k q.c, D.value j b] x) (s ∘ ![q.k, j]))
        from funext fun x => funext fun s => split x s]
    rw [D.mean_mul_sum reg.complete fresh inj]
  -- the owner part has mean `1/32`
  have hown : D.mean (fun x s => ownerFun q b C
      (observe ![D.mark q.k, D.value q.k q.c, D.value j b] x) (s ∘ ![q.k, j])) = 1/32 := by
    have freq := (Profile.single q).type1_freq reg hh (code_single q hpc) b C (!C) 55 (by decide)
    unfold stageMean at freq
    have split1 : ∀ x s, D.stage j b C (!C) x s * (Profile.single q).event 55 x s =
        lowerInd q' q.b (observe (D.singleRows q.i q'.i q'.k q'.zero q'.b q'.c) x)
            (s ∘ ![q.i, q'.i, q'.k]) *
          ownerFun q b C (observe ![D.mark q.k, D.value q.k q.c, D.value j b] x) (s ∘ ![q.k, j]) := by
      intro x s
      have h := stage_e55_split q q' b C (fun _ _ => 1) x s
      simp only [mul_one] at h
      rw [h, ownerPart_observe, mul_comm]
      congr 1
      exact lowerInd_observe q' q.b x s
    rw [show (fun x s => D.stage j b C (!C) x s * (Profile.single q).event 55 x s) =
        (fun x s => lowerInd q' q.b (observe (D.singleRows q.i q'.i q'.k q'.zero q'.b q'.c) x)
            (s ∘ ![q.i, q'.i, q'.k]) *
          ownerFun q b C (observe ![D.mark q.k, D.value q.k q.c, D.value j b] x) (s ∘ ![q.k, j]))
        from funext fun x => funext fun s => split1 x s] at freq
    rw [D.mean_mul_sum reg.complete fresh inj] at freq
    have hind := (Profile.single q').mean_addr reg hh (lowDatum q' q.b)
    rw [show (fun x s => if (Profile.single q').addr x s = lowDatum q' q.b then (1:ℝ) else 0) =
        (fun x s => lowerInd q' q.b (observe (D.singleRows q.i q'.i q'.k q'.zero q'.b q'.c) x)
            (s ∘ ![q.i, q'.i, q'.k]))
        from funext fun x => funext fun s => lowerInd_observe q' q.b x s] at hind
    rw [hind] at freq
    linarith
  -- the lower part has the unrestricted own-C mean
  have hlow : lowC (Profile.single q').code / 8 ≤ D.mean (fun x s => lowerFun q' q.b
      (observe (D.singleRows q.i q'.i q'.k q'.zero q'.b q'.c) x) (s ∘ ![q.i, q'.i, q'.k])) := by
    have u := (Profile.single q').unrestricted_C reg hh (code_single_ne q') (q'.zero != q.b)
    rw [show (fun x s => if (Profile.single q').addr x s = ((0:F), (0:F), q'.zero != q.b) then
          tableSource (Profile.single q').code ((Profile.single q').read x s) else 0) =
        (fun x s => lowerFun q' q.b (observe (D.singleRows q.i q'.i q'.k q'.zero q'.b q'.c) x)
            (s ∘ ![q.i, q'.i, q'.k]))
        from funext fun x => funext fun s => lowerPart_observe q' q.b x s] at u
    linarith
  rw [hmean, hown]
  linarith

/-- The `meanC` field of `MeanBounds` at an owner with an unrestricted, singly represented lower
donor, for every bonus `α ≤ 64` (`E(S | J_C) ≥ 1/8 + α/512`). -/
theorem meanC_of_lower_free (reg : D.Regular) (hh : D.Distinct) (Z : D.Family) (w : OwnerPlan Z)
    {j : J} (q : D.SinglePair j) (hpc : ¬ D.pairedChild j) (q' : D.SinglePair q.i)
    (hZi : Z q.i = .single q') {m : ℕ} (top : D.Top m (D.mark q.k)) (hm : D.ht q.i < m)
    (hfl : ∀ x s, x (D.mark q.i) = 0 → s q.i ≠ q.b →
      ¬ (number (Z q.i).code = 100 ∧ ((Z q.i).item x s).key = 33) → 0 ≤ w.floor q.i q.b x s)
    (hα : (w.numbers j).α ≤ 64) (b C : Bool) :
    (w.numbers j).takeC ≤
      D.stageMean j b C (!C)
        (panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b)) := by
  have h := meanC_lower_free reg hh Z w q hpc q' hZi top hm hfl b C
  have hl : (1:ℝ)/4 ≤ lowC (Profile.single q').code := by
    unfold lowC
    split_ifs <;> norm_num
  unfold Totals.takeC
  linarith

end Final

end Reservations.Selection.System
