import Reservations.PaperLowSpecial

/-!
# The type-one B panel covers the revised 76 target

Only the type-one layout needs this stronger bound. Its adjusted
unrestricted payment is at least 15/64. The contribution of 1/16
from the fresh upper orientation then reaches 19/64.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 1800000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J} {q : D.SinglePair j} {Z : D.Family}

theorem small_fifteen (p : D.Profile j) (reg : D.Regular) (hh : D.Distinct)
    (hL : number p.code = 100) (t : Bool) :
    (15:ℝ)/64 ≤ 8 * D.mean (fun x s =>
      if p.addr x s = ((1:F), (0:F), t) then smallPay p.code (p.read x s) else 0) := by
  have num (L : Layout) (hl : number L = 100) (u : Bool) :
      15 * 50000000000 * (assignmentCount (number L) : Int) ≤ 64 * smallMass L 1 u := by
    cases L <;> first | exact (absurd hl (by decide)) | cases u <;> decide +kernel
  simpa using small_mean p reg hh ((1:F), (0:F), t) 1 t (table_B _ t)
    (by simp [rightBit]) (by norm_num) (num _ hL t)

theorem meanB_small_single (reg : D.Regular) (hh : D.Distinct) (Z : D.Family)
    {j : J} (q : D.SinglePair j) (hpc : ¬ D.pairedChild j) (G : FreeRead (Z q.i))
    (hcode : number (Z q.i).code = 100)
    {m : ℕ} (top : D.Top m (D.mark q.k)) (hm : D.ht q.i < m)
    (b C : Bool) :
    (15/64:ℝ) / 32 ≤ D.stageMean j b C false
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
  have hlow' : (15/64:ℝ) / 8 ≤
      D.mean (fun x s => lowerG (observe G.rows x) (s ∘ G.coins)) := by
    have u := small_fifteen (Z q.i) reg hh hcode ((Z q.i).zero != q.b)
    rw [show (fun x s => if (Z q.i).addr x s = ((1:F), (0:F), (Z q.i).zero != q.b) then
          smallPay (Z q.i).code ((Z q.i).read x s) else 0) =
        (fun x s => lowerG (observe G.rows x) (s ∘ G.coins))
        from funext fun x => funext fun s => lowerObs x s] at u
    linarith
  change _ ≤ D.stageMean j b C false (fun x s => (Profile.single q).event 33 x s * T x s)
  rw [hmean, hown]
  linarith

namespace LowPanel
variable (S : LowPanel q)

theorem B_price76 (reg : D.Regular) (hh : D.Distinct) (w : OwnerPlan Z)
    (hpc : ¬D.pairedChild j) (one : number (Z q.i).code = 100)
    (Y : Mask A → ℝ) (nn : ∀ x, 0 ≤ Y x) (read : D.Earlier (D.ht S.k) Y)
    (offer : Offers w q S.k 33 Y) (mass : 1/32 ≤ D.E 0 (fun x => lowMask q 1 x * Y x))
    (price : (w.numbers j).β ≤ 76) (b C : Bool) : bSide w q b C := by
  have yes := small_repr Z one
  obtain ⟨⟨G⟩,_⟩ := free_repr hh Z yes
  have base := meanB_small_single reg hh Z q hpc G one S.top S.lk b C
  have step := small_gain w q yes (.inr rfl) S.lk S.ki Y nn offer b C false
  have law := low_stage reg hh q hpc S.top S.lk false Y read b C
  simp only [Bool.false_eq_true,↓reduceIte] at law
  unfold smallDraw at step
  unfold bSide Totals.takeB
  linarith only [price,mass,law,step,base]

include S in
theorem represented_B76 (reg : D.Regular) (hh : D.Distinct) (w : OwnerPlan Z)
    (noPair : NoPairedTriple D) (hpc : ¬D.pairedChild j)
    (one : number (Z q.i).code = 100)
    (upper : D.Represented (D.mark q.k)) (hβ : (w.numbers j).β ≤ 76)
    (b C : Bool) : bSide w q b C := by
  obtain ⟨p,hp,pk,_,code⟩ := S.selected hh Z noPair upper
  by_cases ex : S.exceptional
  · refine S.B_price76 reg hh w hpc one _ (fun x => mul_nonneg (by norm_num)
      (miss_bounds _ _).1) ?_ (S.special_B_offer hh w ex hp pk) ?_ hβ b C
    · intro n hn x
      simp only [D.earlier_miss (below_of_top_lt (D.top S.t S.e) S.tk) n hn x]
    rw [S.scaled_mass reg hh]
    norm_num
  let Y : Mask A → ℝ := fun x => 1/2 * ind (S.hit 1 x)
  have read : D.Earlier (D.ht S.k) Y := by
    intro n hn x
    simp only [Y,S.read_hit 1 n hn x]
  have mass : D.E 0 (fun x => lowMask q 1 x * Y x) = 1/32 := by
    simp only [Y,mul_left_comm (lowMask q 1 _) (1/2)]
    rw [D.E_mul,S.hit_mass reg hh ex]
    norm_num
  exact S.B_price76 reg hh w hpc one Y (fun _ => mul_nonneg (by norm_num) (ind_nonneg _))
    read (S.offer_hit w hp pk code (.inr ⟨rfl,rfl⟩)) mass.ge hβ b C

end LowPanel
end Reservations.Selection.System.Transfer
