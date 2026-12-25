import Reservations.PaperAdjustedGain

/-!
# Mask law below the upper mark pivot

With a slot a below the pivot, the upper tests factor out.
The conditional mask below the pivot is given exactly by the
two constraints on a and its own mark.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 2200000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J}

def lowMask (q : D.SinglePair j) (d : F) (x : Mask A) :=
  ind (x (D.value q.i q.b) = d) * miss (D.mark q.i) x

theorem lowMask_mass (reg : D.Regular) (hh : D.Distinct) (q : D.SinglePair j) (d : F) :
    D.E 0 (lowMask q d) = 1/4 := by
  have zero : D.E 0 (lowMask q 0) = 1/4 := by
    have e := D.fair_draw (D.top q.i q.b) (D.bound q.i) (D.earlier_miss (D.mark_lower q.i))
    rw [D.miss_mean,D.fair_mark hh reg.complete] at e
    unfold lowMask
    unfold miss at e ⊢
    linarith only [e]
  rcases binary d with rfl|rfl
  · exact zero
  have law : (fun x => lowMask q 1 x + lowMask q 0 x) = miss (D.mark q.i) := by
    funext x
    rcases binary (x (D.value q.i q.b)) with h|h <;> simp [lowMask,ind,h]
  have e := congrArg (D.E 0) law
  rw [D.E_add,D.miss_mean,D.fair_mark hh reg.complete] at e
  linarith only [zero,e]

theorem low_stage (reg : D.Regular) (hh : D.Distinct) (q : D.SinglePair j)
    (hpc : ¬D.pairedChild j) {m : ℕ} (top : D.Top m (D.mark q.k))
    (lt : D.ht q.i < m) (isC : Bool) (Y : Mask A → ℝ) (read : D.Earlier m Y)
    (b C : Bool) :
    D.stageMean j b C (if isC then !C else false)
        (fun x s => (Profile.single q).event (if isC then 55 else 33) x s * Y x) =
      (1/8) * D.E 0 (fun x => lowMask q (if isC then 0 else 1) x * Y x) := by
  let p := D.chooseProfile hh q.i
  let H := if isC then ownerFun q b C else ownerFunB q b C
  let A₀ := lowMask q (if isC then 0 else 1)
  let f (U : Mask A → ℝ) : Draw J A := fun x s =>
    (A₀ x * U x) * ind (s q.i = !q.b)
  let g : Draw J A := fun x s =>
    H (observe ![D.mark q.k,D.value q.k q.c,D.value j b] x) (s ∘ ![q.k,j])
  let n := if isC then 55 else 33
  let d := if isC then !C else false
  have ki := D.lower_top top (D.mark_lower q.k)
  have ij := q.below
  have hr : D.HighRows m ![D.mark q.k,D.value q.k q.c,D.value j b] :=
    highRows3 top (D.top _ _) (D.top _ _) ki ij (D.bound j) le_rfl
  have hj : ∀ t, m ≤ D.ht (![q.k,j] t) := by
    intro t
    fin_cases t <;> simp <;> omega
  have inj : Function.Injective ![q.k,j] := by
    intro a c hac
    have e := congrArg D.ht hac
    fin_cases a <;> fin_cases c <;> simp at e ⊢ <;> omega
  have sign (s : J → Bool) : s q.i ≠ q.b ↔ s q.i = !q.b := by
    cases s q.i <;> cases q.b <;> decide
  have readA : D.Earlier m A₀ := by
    intro l hl x
    have ha := (D.top q.i q.b).1 l (by omega)
    have hm := D.mark_lower q.i l (by omega)
    simp only [A₀,lowMask,miss,LinearMap.add_apply,ha,hm,add_zero]
  have exactMean (U : Mask A → ℝ) (hu : D.Earlier m U) :
      D.stageMean j b C d (fun x s => (Profile.single q).event n x s * U x) =
        8 * ((D.E 0 (fun x => A₀ x * U x)/2) * D.mean g) := by
    have rf : D.Readable m (f U) := by
      constructor
      · intro l hl x s
        simp only [f,readA l hl x,hu l hl x]
      intro x s t e
      simp only [f,e q.i lt]
    have split (x : Mask A) (s : J → Bool) :
        D.stage j b C d x s * ((Profile.single q).event n x s * U x) =
          f U x s * g x s := by
      cases isC
      · rw [show D.stage j b C d x s * ((Profile.single q).event n x s * U x) =
            ownerPartB q b C x s * (if p.addr x s = ((1:F), (0:F), p.zero != q.b)
              then U x else 0) from stage_e33_gen q p b C (fun x _ => U x) x s]
        simp only [ownerPartB_observe,addr_lowB,symbol_three,sign]
        simp only [A₀,f,lowMask,miss,g,H,Bool.false_eq_true,↓reduceIte]
        by_cases a : x (D.value q.i q.b) = 1 <;> by_cases h : x (D.mark q.i) = 0 <;>
          by_cases r : s q.i = !q.b <;> simp [a,h,r,ind,mul_comm]
      · rw [show D.stage j b C d x s * ((Profile.single q).event n x s * U x) =
            ownerPart q b C x s * (if p.addr x s = ((0:F), (0:F), p.zero != q.b)
              then U x else 0) from stage_e55_gen q p b C (fun x _ => U x) x s]
        simp only [ownerPart_observe,addr_low_gen,symbol_five,sign]
        simp only [A₀,f,lowMask,miss,g,H,↓reduceIte]
        by_cases a : x (D.value q.i q.b) = 0 <;> by_cases h : x (D.mark q.i) = 0 <;>
          by_cases r : s q.i = !q.b <;> simp [a,h,r,ind,mul_comm]
    have coin : D.mean (f U) = D.E 0 (fun x => A₀ x * U x)/2 :=
      D.coin_half q.i (fun x => A₀ x * U x) (!q.b)
    unfold stageMean
    rw [funext fun x => funext (split x), D.mean_mul_readable rf hr ![q.k,j] inj hj H,coin]
  have freq := (Profile.single q).type1_freq reg hh (code_single q hpc) b C d n
    (by cases isC <;> decide)
  have one := exactMean (fun _ => 1) (fun _ _ _ => rfl)
  simp only [mul_one,freq] at one
  have base : D.E 0 A₀ = 1/4 := lowMask_mass reg hh q _
  rw [base] at one
  have val : D.mean g = 1/32 := by linarith only [one]
  exact (exactMean Y read).trans (by rw [val];ring)

end Reservations.Selection.System.Transfer
