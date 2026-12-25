import Reservations.PaperSourceOverlap

/-!
# A homogeneous pair of tests below the owner

The lower donor may be earlier than the upper mark's top.
Remove only the owner's fresh bit. All four remaining slot and
mark conditions on J_C are homogeneous, so each extra homogeneous
test retains at least half the mass.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 1500000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}

theorem mask_five_half (reg : D.Regular) {a b c d e f : A}
    (ha : D.Below D.n a) (hb : D.Below D.n b) (hc : D.Below D.n c)
    (hd : D.Below D.n d) (he : D.Below D.n e) (hf : D.Below D.n f) :
    D.E 0 (fun x => miss a x * miss b x * miss c x * miss d x * miss e x) / 2 ≤
      D.E 0 (fun x => miss a x * miss b x * miss c x * miss d x * miss e x * miss f x) := by
  have h := D.E_halving reg.complete (univ : Finset (Fin 5)) ![a,b,c,d,e]
    (fun k _ => by fin_cases k <;> simpa) f hf
  have eq (x : Mask A) : (∏ k : Fin 5, miss (![a,b,c,d,e] k) x) =
      miss a x * miss b x * miss c x * miss d x * miss e x := by
    simp [Fin.prod_univ_succ, mul_assoc]
  simp_rw [eq] at h
  convert h using 2
  funext x
  ring

variable [Fintype J]
theorem stage_fresh_bit (j : J) (b C : Bool) (f : Mask A → ℝ)
    (g : (J → Bool) → ℝ) (hf : D.Earlier (D.ht j) f) :
    D.mean (fun x s => (f x * g s) * ind (decide (x (D.value j b) = 0) = C)) =
      D.E 0 f * ((∑ s, g s)/samples J) / 2 := by
  have hm : D.mean (fun x s => f x * g s) = D.E 0 f * ((∑ s, g s)/samples J) := by
    unfold mean
    simp_rw [← mul_sum, mul_div_assoc, D.E_mul']
  have half := D.half_slot j b (f:=fun x s => f x * g s)
    (fun s l hl x => by dsimp only; rw [hf l hl x])
  cases C
  · have eq (x : Mask A) (s : J → Bool) :
        f x * g s * ind (decide (x (D.value j b) = 0) = false) =
          f x * g s - miss (D.value j b) x * (f x * g s) := by
      by_cases h : x (D.value j b) = 0 <;> simp [ind,miss,h]
    rw [funext fun x => funext (eq x),D.mean_sub,half,hm]
    ring
  · have eq (x : Mask A) (s : J → Bool) :
        f x * g s * ind (decide (x (D.value j b) = 0) = true) =
          miss (D.value j b) x * (f x * g s) := by
      by_cases h : x (D.value j b) = 0 <;> simp [ind,miss,h]
    rw [funext fun x => funext (eq x),half,hm]

theorem stage_jc_pair (reg : D.Regular) (hh : D.Distinct) {j : J} (q : D.SinglePair j)
    (hpc : ¬ D.pairedChild j) {u v : A} (hu : D.Below (D.ht j) u)
    (hv : D.Below (D.ht j) v) (b C : Bool) :
    (1:ℝ)/128 ≤ D.stageMean j b C (!C) (fun x s =>
      (Profile.single q).event 55 x s * ind (x u = 0 ∧ x v = 0)) := by
  let f := fun x : Mask A => miss (D.mark q.k) x * miss (D.mark q.i) x *
    miss (D.value q.i q.b) x * miss (D.value q.k q.c) x
  let h := fun x : Mask A => f x * miss u x * miss v x
  let g := fun s : J → Bool => ind (decide (s q.i = q.b) = false) *
    ind (decide (s q.k = q.c) = false) * ind (decide (s j = b) = !C)
  let c := fun x : Mask A => ind (decide (x (D.value j b) = 0) = C)
  have mf : D.Earlier (D.ht j) f := by
    have h₁ : D.Below (D.ht j) (D.mark q.k) :=
      fun l hl => D.mark_lower q.k l (q.below.le.trans hl)
    have h₂ : D.Below (D.ht j) (D.mark q.i) :=
      fun l hl => D.mark_lower q.i l ((q.earlier.trans q.below).le.trans hl)
    intro l hl x
    simp only [f,D.earlier_miss h₁ l hl x,D.earlier_miss h₂ l hl x,
      D.earlier_miss (below_of_top_lt (D.top q.i q.b) (q.earlier.trans q.below)) l hl x,
      D.earlier_miss (below_of_top_lt (D.top q.k q.c) q.below) l hl x]
  have mh : D.Earlier (D.ht j) h := by
    intro l hl x
    simp only [h,mf l hl x,D.earlier_miss hu l hl x,D.earlier_miss hv l hl x]
  have eq (x : Mask A) (s : J → Bool) :
      D.stage j b C (!C) x s * (Profile.single q).event 55 x s = f x * g s * c x := by
    rw [stage_e55_high q (D.chooseProfile hh q.i) b C]
    change ind (x (D.mark q.k) = 0) * ind (x (D.mark q.i) = 0 ∧
      x (D.value q.i q.b) = 0 ∧ decide (s q.i = q.b) = false ∧ x (D.value q.k q.c) = 0 ∧
      decide (s q.k = q.c) = false ∧ decide (x (D.value j b) = 0) = C ∧
      decide (s j = b) = !C) = _
    simp only [f,g,c,miss,ind_and]
    ring!
  have eq' (x : Mask A) (s : J → Bool) :
      D.stage j b C (!C) x s * ((Profile.single q).event 55 x s * ind (x u = 0 ∧ x v = 0)) =
        h x * g s * c x := by
    rw [←mul_assoc,eq,ind_and]
    unfold h miss
    ring
  have freq := (Profile.single q).type1_freq reg hh (code_single q hpc) b C (!C) 55 (by decide)
  unfold stageMean at freq ⊢
  rw [funext fun x => funext (eq x),stage_fresh_bit j b C f g mf] at freq
  rw [funext fun x => funext (eq' x),stage_fresh_bit j b C h g mh]
  have a : D.Below D.n u := fun l hl => hu l ((D.bound j).le.trans hl)
  have d : D.Below D.n v := fun l hl => hv l ((D.bound j).le.trans hl)
  have bound : D.E 0 f / 4 ≤ D.E 0 h := by
    have e := mask_four_half reg (D.mark_below q.k) (D.mark_below q.i)
      (D.value_below q.i q.b) (D.value_below q.k q.c) a
    have e' := mask_five_half reg (D.mark_below q.k) (D.mark_below q.i)
      (D.value_below q.i q.b) (D.value_below q.k q.c) a d
    unfold h f
    linarith only [e,e']
  have nn : 0 ≤ (∑ s, g s)/samples J := by
    exact div_nonneg (sum_nonneg fun _ _ =>
      mul_nonneg (mul_nonneg (ind_nonneg _) (ind_nonneg _)) (ind_nonneg _)) samples_pos.le
  linarith only [freq,mul_le_mul_of_nonneg_right bound nn]
end Reservations.Selection.System.Transfer
