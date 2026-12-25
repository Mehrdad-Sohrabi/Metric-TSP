import Reservations.PaperAdjustedCells

/-!
# The adjusted lower mean at a fresh upper pivot

The independent-row factorization at the owner leaves the
conditional law of the lower readout unchanged. We apply this
to the adjusted reward, with no restrictions on upper payments.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 2000000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A} [Fintype J]

theorem meanC_small (reg : D.Regular) (hh : D.Distinct) (Z : D.Family)
    {j : J} (q : D.SinglePair j) (hpc : ¬ D.pairedChild j) (G : FreeRead (Z q.i))
    (hcode : number (Z q.i).code = 100)
    {m : ℕ} (top : D.Top m (D.mark q.k)) (hm : D.ht q.i < m)
    (b C : Bool) :
    (1/4:ℝ) / 32 ≤ D.stageMean j b C (!C)
      (fun x s => (Profile.single q).event 55 x s *
        smallPay (Z q.i).code ((Z q.i).read x s)) := by
  have e3 : D.ht q.i < D.ht q.k := q.earlier
  have e4 : D.ht q.k < D.ht j := q.below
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
  let T : Draw J A := fun x s => smallPay (Z q.i).code ((Z q.i).read x s)
  let lowerG : (G.R → F) → (G.U → Bool) → ℝ := fun v t =>
    if (encode (G.rd v t)).1 = σ then smallPay (Z q.i).code (G.rd v t) else 0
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
  have hlow' : (1/4:ℝ) / 8 ≤
      D.mean (fun x s => lowerG (observe G.rows x) (s ∘ G.coins)) := by
    have u := small_meanC (Z q.i) reg hh hcode ((Z q.i).zero != q.b)
    rw [show (fun x s => if (Z q.i).addr x s = ((0:F), (0:F), (Z q.i).zero != q.b) then
          smallPay (Z q.i).code ((Z q.i).read x s) else 0) =
        (fun x s => lowerG (observe G.rows x) (s ∘ G.coins))
        from funext fun x => funext fun s => lowerObs x s] at u
    linarith
  change _ ≤ D.stageMean j b C (!C) (fun x s => (Profile.single q).event 55 x s * T x s)
  rw [hmean, hown]
  linarith

theorem meanB_small (reg : D.Regular) (hh : D.Distinct) (Z : D.Family)
    {j : J} (q : D.SinglePair j) (hpc : ¬ D.pairedChild j) (G : FreeRead (Z q.i))
    (hcode : number (Z q.i).code ≠ 0)
    {m : ℕ} (top : D.Top m (D.mark q.k)) (hm : D.ht q.i < m)
    (b C : Bool) :
    (7/32:ℝ) / 32 ≤ D.stageMean j b C false
      (fun x s => (Profile.single q).event 33 x s *
        smallPay (Z q.i).code ((Z q.i).read x s)) := by
  have e3 : D.ht q.i < D.ht q.k := q.earlier
  have e4 : D.ht q.k < D.ht j := q.below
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
  let T : Draw J A := fun x s => smallPay (Z q.i).code ((Z q.i).read x s)
  let lowerG : (G.R → F) → (G.U → Bool) → ℝ := fun v t =>
    if (encode (G.rd v t)).1 = σ then smallPay (Z q.i).code (G.rd v t) else 0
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
  have hlow' : (7/32:ℝ) / 8 ≤
      D.mean (fun x s => lowerG (observe G.rows x) (s ∘ G.coins)) := by
    have u := small_meanB (Z q.i) reg hh hcode ((Z q.i).zero != q.b)
    rw [show (fun x s => if (Z q.i).addr x s = ((1:F), (0:F), (Z q.i).zero != q.b) then
          smallPay (Z q.i).code ((Z q.i).read x s) else 0) =
        (fun x s => lowerG (observe G.rows x) (s ∘ G.coins))
        from funext fun x => funext fun s => lowerObs x s] at u
    linarith
  change _ ≤ D.stageMean j b C false (fun x s => (Profile.single q).event 33 x s * T x s)
  rw [hmean, hown]
  linarith

end Reservations.Selection.System.Transfer
