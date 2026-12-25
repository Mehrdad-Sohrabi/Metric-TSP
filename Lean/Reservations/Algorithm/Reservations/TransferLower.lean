import Reservations.TransferHistory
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

/-! ## SourceLink -/

theorem src_ge_table (Z : D.Family) (w : OwnerPlan Z) {l i : J} {b : Bool} {x : Mask A} {s : J → Bool}
    (hl : l ≠ i) (act : x (D.mark i) = 0) (hn : s i ≠ b) (low : number (Z i).code < 330)
    (blind : (Z i).read x (flip l s) = (Z i).read x s)
    (hfl : ¬ (number (Z i).code = 100 ∧ ((Z i).item x s).key = 33) → 0 ≤ w.floor i b x s)
    (hfl' : ¬ (number (Z i).code = 100 ∧ ((Z i).item x (flip l s)).key = 33) →
      0 ≤ w.floor i b x (flip l s)) :
    tableSource (Z i).code ((Z i).read x s) ≤ w.src l i b x s := by
  have hn' : flip l s i ≠ b := by
    simp only [flip, ite_eq_right hl.symm]
    exact hn
  have h₁ := slotSourceF_ge_table Z w.floor act hn low hfl
  have h₂ := slotSourceF_ge_table Z w.floor act hn' low hfl'
  rw [blind] at h₂
  exact le_min h₁ h₂


/-! ## MeanLower -/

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


/-! ## MeanLowerGen -/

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


/-! ## MeanLowerB -/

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


/-! ## PlanFloor -/

theorem OwnerPlan.floor_nonneg {Z : D.Family} (w : OwnerPlan Z) (i : J) (b : Bool) (x : Mask A)
    (s : J → Bool) (h33 : ¬ (number (Z i).code = 100 ∧ ((Z i).item x s).key = 33)) :
    0 ≤ w.floor i b x s := by
  unfold OwnerPlan.floor
  split_ifs with h0 h1
  · -- type zero
    have hz : ∃ no, Z i = .empty no := by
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
    obtain ⟨no, hp⟩ := hz
    have hb := w.zeroBudget i no hp b (decide (x (D.value i b) = 0))
    apply mul_nonneg (by norm_num)
    exact extendFee_nonneg (fun x s => (w.zeroRange i x s).1) (fun x s => (w.zeroRange i x s).2)
      hb x s
  · -- type one, off key 33
    have hk : ((Z i).item x s).key ≠ 33 := fun e => h33 ⟨h1, e⟩
    have hq : ∃ q : D.SinglePair i, Z i = .single q ∧ ¬ D.pairedChild i := by
      cases hp : Z i with
      | empty no =>
        rw [hp] at h1
        simp [Profile.code, number] at h1
      | single q =>
        refine ⟨q, rfl, fun hpc => ?_⟩
        rw [hp] at h1
        simp [Profile.code, hpc, number] at h1
      | double P =>
        have := code_double P
        rw [hp] at h1
        omega
    obtain ⟨q, hp, hpc⟩ := hq
    have he : (Z i).event 33 x s = 0 := by simp [Profile.event, ind, hk]
    rw [he, sub_zero]
    apply mul_nonneg (by norm_num)
    have hr := w.needRange i q hp hpc (decide (x (D.value i b) = 0))
    have hb := w.budget i q hp hpc b (decide (x (D.value i b) = 0))
    rw [hp] at *
    exact extendFee_nonneg (fun x s => (hr x s).1) (fun x s => (hr x s).2) hb x s
  · exact le_rfl

theorem meanC_free_single' (reg : D.Regular) (hh : D.Distinct) (Z : D.Family) (w : OwnerPlan Z)
    {j : J} (q : D.SinglePair j) (hpc : ¬ D.pairedChild j) (q' : D.SinglePair q.i)
    (hZi : Z q.i = .single q') {m : ℕ} (top : D.Top m (D.mark q.k)) (hm : D.ht q.i < m)
    (hα : (w.numbers j).α ≤ 64) (b C : Bool) :
    (w.numbers j).takeC ≤
      D.stageMean j b C (!C)
        (panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b)) :=
  meanC_free_single reg hh Z w q hpc q' hZi top hm
    (fun x s _ _ h33 => w.floor_nonneg q.i q.b x s h33) hα b C

theorem meanC_free_double' (reg : D.Regular) (hh : D.Distinct) (Z : D.Family) (w : OwnerPlan Z)
    {j : J} (q : D.SinglePair j) (hpc : ¬ D.pairedChild j) (P : D.Doubled q.i)
    (hZi : Z q.i = .double P) (hlow : number (Z q.i).code < 330)
    {m : ℕ} (top : D.Top m (D.mark q.k)) (hm : D.ht q.i < m)
    (hα : (w.numbers j).α ≤ 128) (b C : Bool) :
    (w.numbers j).takeC ≤
      D.stageMean j b C (!C)
        (panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b)) :=
  meanC_free_double reg hh Z w q hpc P hZi hlow top hm
    (fun x s _ _ h33 => w.floor_nonneg q.i q.b x s h33) hα b C

theorem meanB_free' (reg : D.Regular) (hh : D.Distinct) (Z : D.Family) (w : OwnerPlan Z)
    {j : J} (q : D.SinglePair j) (hpc : ¬ D.pairedChild j) (G : FreeRead (Z q.i))
    (hcode : number (Z q.i).code ≠ 0) (hlow : number (Z q.i).code < 330)
    {m : ℕ} (top : D.Top m (D.mark q.k)) (hm : D.ht q.i < m)
    (hβ : (w.numbers j).β ≤ 56) (b C : Bool) :
    (w.numbers j).takeB ≤
      D.stageMean j b C false
        (panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b)) :=
  meanB_free reg hh Z w q hpc G hcode hlow top hm
    (fun x s _ _ h33 => w.floor_nonneg q.i q.b x s h33) hβ b C


/-! ## MeanLower33 -/

theorem src_ge_table_all (Z : D.Family) (w : OwnerPlan Z) {l i : J} {b : Bool} {x : Mask A} {s : J → Bool}
    (hl : l ≠ i) (act : x (D.mark i) = 0) (hn : s i ≠ b)
    (blind : (Z i).read x (flip l s) = (Z i).read x s)
    (hfl : ¬ (number (Z i).code = 100 ∧ ((Z i).item x s).key = 33) → 0 ≤ w.floor i b x s)
    (hfl' : ¬ (number (Z i).code = 100 ∧ ((Z i).item x (flip l s)).key = 33) →
      0 ≤ w.floor i b x (flip l s)) :
    tableSource (Z i).code ((Z i).read x s) ≤ w.src l i b x s := by
  have hn' : flip l s i ≠ b := by
    simp only [flip, ite_eq_right hl.symm]
    exact hn
  have h₁ := slotSourceF_ge_table_all Z w.floor act hn hfl
  have h₂ := slotSourceF_ge_table_all Z w.floor act hn' hfl'
  rw [blind] at h₂
  exact le_min h₁ h₂

theorem meanC_free_all (reg : D.Regular) (hh : D.Distinct) (Z : D.Family) (w : OwnerPlan Z)
    {j : J} (q : D.SinglePair j) (hpc : ¬ D.pairedChild j) (G : FreeRead (Z q.i))
    (hcode : number (Z q.i).code ≠ 0)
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

theorem meanB_free_all (reg : D.Regular) (hh : D.Distinct) (Z : D.Family) (w : OwnerPlan Z)
    {j : J} (q : D.SinglePair j) (hpc : ¬ D.pairedChild j) (G : FreeRead (Z q.i))
    (hcode : number (Z q.i).code ≠ 0)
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

theorem meanC_free_double_all (reg : D.Regular) (hh : D.Distinct) (Z : D.Family) (w : OwnerPlan Z)
    {j : J} (q : D.SinglePair j) (hpc : ¬ D.pairedChild j) (P : D.Doubled q.i)
    (hZi : Z q.i = .double P) {m : ℕ} (top : D.Top m (D.mark q.k)) (hm : D.ht q.i < m)
    (hα : (w.numbers j).α ≤ 128) (b C : Bool) :
    (w.numbers j).takeC ≤
      D.stageMean j b C (!C)
        (panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b)) := by
  have G : FreeRead (Z q.i) := hZi ▸ freeDouble hh P
  have h300 : 300 ≤ number (Z q.i).code := by rw [hZi]; exact code_double P
  have hcode : number (Z q.i).code ≠ 0 := by omega
  have h := meanC_free_all reg hh Z w q hpc G hcode top hm
    (fun x s _ _ h33 => w.floor_nonneg q.i q.b x s h33) b C
  have hl : lowC (Z q.i).code = 3/8 := by
    unfold lowC
    rw [ite_eq_right (by omega)]
  rw [hl] at h
  unfold Totals.takeC
  linarith

theorem meanB_free_all' (reg : D.Regular) (hh : D.Distinct) (Z : D.Family) (w : OwnerPlan Z)
    {j : J} (q : D.SinglePair j) (hpc : ¬ D.pairedChild j) (G : FreeRead (Z q.i))
    (hcode : number (Z q.i).code ≠ 0) {m : ℕ} (top : D.Top m (D.mark q.k)) (hm : D.ht q.i < m)
    (hβ : (w.numbers j).β ≤ 56) (b C : Bool) :
    (w.numbers j).takeB ≤
      D.stageMean j b C false
        (panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b)) := by
  have h := meanB_free_all reg hh Z w q hpc G hcode top hm
    (fun x s _ _ h33 => w.floor_nonneg q.i q.b x s h33) b C
  unfold Totals.takeB
  linarith

end Reservations.Selection.System.Transfer
#print axioms Reservations.Selection.System.Transfer.meanB_free_all'
