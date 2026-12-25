import Reservations.TransferBoundary
import Reservations.TransferFeeSignal
import Reservations.TransferLower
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

/-! ## MeanLowerZero -/

/-- One fixed neighboring pivot can lose at most 1/32 from the
interpolated zero-type increase. Both panels therefore attain 15/32. -/
theorem adaptive_zero (reg : D.Regular) (hh : D.Distinct) (Z : D.Family) (w : OwnerPlan Z)
    (hw : NeedsReadable w) {j : J} (q : D.SinglePair j)
    (h0 : number (Z q.i).code = 0) {m : ℕ} (top : D.Top m (D.mark q.k)) (hm : D.ht q.i < m)
    (b C z : Bool) :
    (15:ℝ)/1024 ≤ D.stageMean j b C (if z then !C else false)
      (panelExcess (Profile.single q) (if z then 55 else 33) (w.src j q.k q.c) (w.src j q.i q.b)) := by
  let f := signal w q.i q.b z
  let H := if z then ownerPart q b C else ownerPartB q b C
  have high : D.ht q.i < level D q.k := hm.trans_eq
    (D.unique_top top (D.height_top reg (hh.nz q.k)))
  obtain ⟨δ,t⟩ := shift_exists D m (D.lower_top top (D.mark_below _))
  have mass : 15/512 ≤ D.mean (fun x s => miss (D.mark q.k) x * f x s) := by
    have m1 : D.mean f = 1/16 := signal_mean reg hh h0 q.b z
    have m2 : D.mean (fun x s => |f (x+δ) s - f x s|) ≤ 1/128 :=
      signal_loss reg hh hw h0 q.b z hm t
    linarith only [m1,m2,t.lower top f]
  have cost : D.mean (fun x s => H x s * f x s) =
      D.mean (fun x s => miss (D.mark q.k) x * f x s) / 16 :=
    owner_invariant reg hh q high (stable_signal hw q.b z) b C z
  let key : ℕ := if z then 55 else 33
  let T := w.src j q.i q.b
  have point (x : Mask A) (s : J → Bool) :
      (Profile.single q).event key x s * T x s ≤
      panelExcess (Profile.single q) key (w.src j q.k q.c) T x s := by
    unfold panelExcess clipSum T
    exact mul_le_mul_of_nonneg_left
      (le_min (w.src_range j q.i q.b x s).2 (le_add_of_nonneg_left (w.src_range _ _ _ _ _).1))
      (ind_nonneg _)
  refine le_trans ?_ (D.stage_mono j b C (if z then !C else false) point)
  have low (x : Mask A) (s : J → Bool) : H x s * f x s ≤
      D.stage j b C (if z then !C else false) x s * ((Profile.single q).event key x s * T x s) := by
    have sub := signal_le reg hh Z w hw q.b z (q.earlier.trans q.below) h0 x s
    cases z
    · change ownerPartB q b C x s * _ ≤ D.stage j b C false x s *
        ((Profile.single q).event 33 x s * T x s)
      rw [stage_e33_gen q (Z q.i)]
      exact mul_le_mul_of_nonneg_left sub (ind_nonneg _)
    change ownerPart q b C x s * _ ≤ D.stage j b C (!C) x s *
      ((Profile.single q).event 55 x s * T x s)
    rw [stage_e55_gen q (Z q.i)]
    exact mul_le_mul_of_nonneg_left sub (ind_nonneg _)
  unfold stageMean
  linarith only [D.mean_mono low,cost,mass]

theorem meanC_zero_lower (reg : D.Regular) (hh : D.Distinct) (Z : D.Family) (w : OwnerPlan Z)
    (hw : NeedsReadable w) {j : J} (q : D.SinglePair j) (hpc : ¬ D.pairedChild j)
    (h0 : number (Z q.i).code = 0) {m : ℕ} (top : D.Top m (D.mark q.k)) (hm : D.ht q.i < m)
    (b C : Bool) :
    (15:ℝ)/1024 ≤
      D.stageMean j b C (!C)
        (panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b)) :=
  adaptive_zero reg hh Z w hw q h0 top hm b C true

theorem meanB_zero_lower (reg : D.Regular) (hh : D.Distinct) (Z : D.Family) (w : OwnerPlan Z)
    (hw : NeedsReadable w) {j : J} (q : D.SinglePair j) (hpc : ¬ D.pairedChild j)
    (h0 : number (Z q.i).code = 0) {m : ℕ} (top : D.Top m (D.mark q.k)) (hm : D.ht q.i < m)
    (b C : Bool) :
    (15:ℝ)/1024 ≤
      D.stageMean j b C false
        (panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b)) :=
  adaptive_zero reg hh Z w hw q h0 top hm b C false

theorem means_zero_lower (reg : D.Regular) (hh : D.Distinct) (Z : D.Family) (w : OwnerPlan Z)
    (hw : NeedsReadable w) {j : J} (q : D.SinglePair j) (hpc : ¬ D.pairedChild j)
    (h0 : number (Z q.i).code = 0) {m : ℕ} (top : D.Top m (D.mark q.k)) (hm : D.ht q.i < m)
    (hα : (w.numbers j).α ≤ 176) (hβ : (w.numbers j).β ≤ 120) (b C : Bool) :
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


/-! ## MeanLowerAll -/

theorem meanBounds_lower_free (reg : D.Regular) (hh : D.Distinct) (Z : D.Family) (w : OwnerPlan Z)
    (hw : NeedsReadable w) {j : J} (q : D.SinglePair j) (hpc : ¬ D.pairedChild j)
    {m : ℕ} (top : D.Top m (D.mark q.k)) (hm : D.ht q.i < m)
    (hα : (w.numbers j).α ≤ 64) (hβ : (w.numbers j).β ≤ 56) (b C : Bool) :
    (w.numbers j).takeC ≤
        D.stageMean j b C (!C)
          (panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b)) ∧
      (w.numbers j).takeB ≤
        D.stageMean j b C false
          (panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b)) := by
  cases hp : Z q.i with
  | empty no =>
    have h0 : number (Z q.i).code = 0 := by rw [hp]; rfl
    exact means_zero_lower reg hh Z w hw q hpc h0 top hm (by linarith) (by linarith) b C
  | single q' =>
    have G : FreeRead (Z q.i) := hp ▸ freeSingle hh q'
    have hcode : number (Z q.i).code ≠ 0 := by rw [hp]; exact code_single_ne q'
    exact ⟨meanC_free_single' reg hh Z w q hpc q' hp top hm hα b C,
      meanB_free_all' reg hh Z w q hpc G hcode top hm hβ b C⟩
  | double P =>
    have G : FreeRead (Z q.i) := hp ▸ freeDouble hh P
    have h300 : 300 ≤ number (Z q.i).code := by rw [hp]; exact code_double P
    have hcode : number (Z q.i).code ≠ 0 := by omega
    exact ⟨meanC_free_double_all reg hh Z w q hpc P hp top hm (by linarith) b C,
      meanB_free_all' reg hh Z w q hpc G hcode top hm hβ b C⟩


/-! ## MeanMid -/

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

end Reservations.Selection.System.Transfer
#print axioms Reservations.Selection.System.Transfer.meanBounds_free_or_mid
