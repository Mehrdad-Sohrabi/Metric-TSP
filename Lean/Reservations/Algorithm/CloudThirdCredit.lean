import CloudThirdBet

/-! Additional credit for an exception detected by a lower slot. -/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 9200
variable {I J A : Type} [AddCommGroup A] [Module F A] (D : System I J A)

abbrev Hint (J : Type) := Option (J × J × Bool)

def tall (j i l : J) (d : Bool) : Prop :=
  D.ht l < D.ht i ∧ (∃ b, D.mark j = D.value i b + D.value l d) ∧
  ¬D.Below (D.ht l) (D.mark i)

def advised (j : J) (h : Hint J) : Prop :=
  match h with
  | none => ∀ i l d, ¬D.tall j i l d
  | some (i,l,d) => D.tall j i l d

def factor (h : Hint J) : ℝ :=
  match h with
  | none => 1
  | some _ => 11/10

theorem factor_ge (h : Hint J) : 1 ≤ factor h := by
  cases h <;> norm_num [factor]

def creditRate (i : J) (x : Mask A) := (β/10+α)*miss (D.mark i) x - α

def rebate (k : ℕ) (x : Mask A) (s : J → Bool) (h : Hint J) : ℝ :=
  match h with
  | none => 0
  | some (i,l,d) =>
      if D.Below k (D.mark i) then
        D.creditRate i x * ind (D.value l d ∈ D.L x s k)
      else 0

variable (k : ℕ) (x : Mask A) (s : J → Bool) {j i l : J} {d : Bool} {h : Hint J}

theorem lower_witness (ht : D.tall j i l d) (hl : D.Below k (D.mark i)) : D.ht l < k :=
  lt_of_not_ge fun he => ht.2.2 (fun m hm => hl m (he.trans hm))

theorem rebate_start (hh : D.advised j h) : D.rebate 0 x s h = 0 := by
  rcases h with _|⟨i,l,d⟩
  · rfl
  have hn : ¬D.Below 0 (D.mark i) := fun hl =>
    (Nat.not_lt_zero _ (D.lower_witness 0 (j:=j) (l:=l) (d:=d) hh hl))
  simp only [rebate,ite_eq_right hn]

theorem credit_nonpositive (ht : D.Top k (D.mark i)) :
    D.change D.bias k (D.creditRate i) x ≤ 0 := by
  have h := (D.change_tight k x ht).2
  have he : D.change D.bias k (D.creditRate i) x =
      (β/10+α)*D.change D.bias k (miss (D.mark i)) x - α := by
    unfold change creditRate
    ring
  rw [he]
  norm_num [α,β,q] at h ⊢
  linarith only [h]

theorem rebate_toss (hh : D.advised j h) (_hk : k < D.n) :
    D.toss k x s (fun y t => D.rebate (k+1) y t h) ≤ D.rebate k x s h := by
  rcases h with _|⟨i,l,d⟩
  · simp only [rebate,D.toss_const,le_refl]
  change D.tall j i l d at hh
  by_cases ha : D.Below k (D.mark i)
  · have hb : D.Below (k+1) (D.mark i) := fun m hm => ha _ (by omega)
    have hl := D.lower_witness k hh ha
    have h₀ : D.Below k (D.value l d) := fun m hm => (D.top l d).1 _ (hl.trans_le hm)
    have h₁ : D.Below (k+1) (D.value l d) := fun m hm => h₀ _ (by omega)
    apply D.toss_cap
    intro y hy
    have hw : D.value l d ∈ D.L x (D.turn k s) k ↔ D.value l d ∈ D.L x s k := by
      simp only [L,D.turn_run]
    simp only [rebate,ite_eq_left ha,ite_eq_left hb,D.next_lanes k x _ hy,
      D.stable x _ h₀ (Nat.le_succ k),hw,creditRate,miss,D.next_apply k x hy ha]
    exact le_of_eq (by ring)
  by_cases hb : D.Below (k+1) (D.mark i)
  · have H := D.credit_nonpositive k x (Below.step D hb ha)
    let Y := fun t => ind (D.value l d ∈ D.L x t (k+1))
    have hY : 0 ≤ (Y s + Y (D.turn k s))/2 := div_nonneg
        (add_nonneg (ind_nonneg _) (ind_nonneg _)) (by norm_num)
    have e : D.Next k x (x+D.test k) := .inr rfl
    simp only [rebate,ite_eq_right ha,ite_eq_left hb,toss,change,D.next_lanes k x _ e]
    have hf := mul_nonpos_of_nonpos_of_nonneg H hY
    unfold change at hf
    dsimp only [Y] at hf
    linarith only [hf]
  simp only [rebate,ite_eq_right ha,ite_eq_right hb,D.toss_const,le_refl]

def paid (k : ℕ) (x : Mask A) (s : J → Bool) (j : J) :=
  ind (D.mark j ∈ D.L x s k)

def acceptedNow (k : ℕ) (x : Mask A) (s : J → Bool) (j : J) :=
  ind (D.Clear j (D.run x s k))

theorem paired_now (ht : D.Top k (D.mark j)) :
    2*(D.paid (k+1) x s j + D.paid (k+1) x (D.turn k s) j) +
      D.acceptedNow (k+1) x s j + D.acceptedNow (k+1) x (D.turn k s) j ≤ 2 := by
  have hk := D.lower_top ht (D.mark_below j)
  cases ho : D.owner k with
  | none =>
    have hn (t : J → Bool) : D.paid (k+1) x t j = 0 := by
      rw [paid,← D.stable x t ht.1 hk]
      exact ite_eq_right (D.unmarked x t ht ho)
    rw [hn,hn]
    unfold acceptedNow
    linarith only [ind_le_one (D.Clear j (D.run x s (k+1))),
      ind_le_one (D.Clear j (D.run x (D.turn k s) (k+1)))]
  | some i =>
    obtain rfl := (D.owner_eq _ _).mp ho
    rw [D.turn_eq]
    have H (t u : J → Bool) (hf : D.Falls x t (D.mark j))
        (he : D.run x t (D.ht i) = D.run x u (D.ht i)) :
        D.acceptedNow (D.ht i+1) x u j = 0 := by
      apply ite_eq_right
      intro a
      have h' := ((D.entry x t i ht).mp hf).2
      simp only [L,he] at h'
      exact a.2 (D.slot i (t i)) (D.L_mono x u (Nat.le_succ _) h')
    have he (t : J → Bool) :
        D.paid (D.ht i+1) x t j = ind (D.Falls x t (D.mark j)) := by
      rw [paid,Falls,D.stable x t ht.1 hk]
    rw [he,he]
    by_cases hf : D.Falls x s (D.mark j) ∨ D.Falls x (flip i s) (D.mark j)
    · have hp := (D.pair_cap x s i ht).trans (ind_le_one _)
      rcases hf with hf|hf
      · rw [H s s hf rfl,H s _ hf (D.flip_run x s i).symm]
        linarith only [hp]
      rw [H _ s hf (D.flip_run x s i),H _ _ hf rfl]
      linarith only [hp]
    push Not at hf
    rw [ind,ite_eq_right hf.1,ind,ite_eq_right hf.2]
    unfold acceptedNow
    linarith only [ind_le_one (D.Clear j (D.run x s (D.ht i+1))),
      ind_le_one (D.Clear j (D.run x (flip i s) (D.ht i+1)))]

theorem paired_tall (hh : D.tall j i l d) :
    let Y := ind (D.value l d ∈ D.L x s (D.ht i))
    D.paid (D.ht i+1) x s j + D.paid (D.ht i+1) x (flip i s) j ≤ miss (D.mark i) x * Y ∧
    D.acceptedNow (D.ht i+1) x s j + D.acceptedNow (D.ht i+1) x (flip i s) j ≤ 2*(1-Y) := by
  obtain ⟨hl,⟨b,he⟩,_⟩ := hh
  have ht := D.repr_top b d hl he
  have hb : D.Below (D.ht i) (D.value l d) := fun k h => (D.top l d).1 k (hl.trans_le h)
  have hf (t : J → Bool) :
      D.paid (D.ht i+1) x t j =
      ind (D.Falls x t (D.value i b))*ind (D.Falls x t (D.value l d)) := by
    rw [paid,← D.stable x t ht.1 (D.bound i),← show D.Falls x t (D.mark j) =
      (D.mark j ∈ D.L x t D.n) from rfl,he,D.product _ _ i l b d hl,ind_and]
  constructor
  · rw [hf s,hf (flip i s),D.flip_lower x s i hb,← add_mul,D.slot_paired]
    rw [show D.Falls x s (D.value l d) ↔ D.value l d ∈ D.L x s (D.ht i) from
      D.stable x s hb (D.bound i).le]
    exact mul_le_mul_of_nonneg_right
      (ind_imp (fun a => a.1 : D.Allowed x s i → x (D.mark i) = 0)) (ind_nonneg _)
  by_cases h : D.value l d ∈ D.L x s (D.ht i)
  · have hz (t : J → Bool) (ht' : D.run x t (D.ht i) = D.run x s (D.ht i)) :
        D.acceptedNow (D.ht i+1) x t j = 0 := by
      apply ite_eq_right
      intro H
      apply H.2 (D.slot i b)
      change D.mark j + D.value i b ∈ D.L x t (D.ht i+1)
      rw [he,add_right_comm,double_zero,zero_add]
      apply D.L_mono x t (Nat.le_succ _)
      simpa only [L,ht'] using h
    norm_num [hz s rfl,hz _ (D.flip_run x s i),ind,h]
  rw [show ind (D.value l d ∈ D.L x s (D.ht i)) = 0 from ite_eq_right h]
  unfold acceptedNow
  linarith only [ind_le_one (D.Clear j (D.run x s (D.ht i+1))),
    ind_le_one (D.Clear j (D.run x (flip i s) (D.ht i+1)))]

theorem rebate_bound (ht : D.Top k (D.mark j)) (hh : D.advised j h) :
    let μ := D.change D.bias k (miss (D.mark j)) x
    μ * (factor h * (D.paid (k+1) x s j + D.paid (k+1) x (D.turn k s) j) +
      (D.acceptedNow (k+1) x s j + D.acceptedNow (k+1) x (D.turn k s) j)/2) ≤
        μ + D.rebate k x s h := by
  have hm := D.change_tight k x ht
  have h0 := D.change_positive (k:=k) (fun y => (miss_bounds (D.mark j) y).1) x
  rcases h with _|⟨i,l,d⟩
  · simp only [factor,rebate]
    linarith only [mul_le_mul_of_nonneg_left (D.paired_now k x s ht) h0]
  change D.tall j i l d at hh
  obtain ⟨b,he⟩ := hh.2.1
  obtain rfl := D.unique_top (D.repr_top b d hh.1 he) ht
  have hp := D.paired_tall x s hh
  let μ := D.change D.bias (D.ht i) (miss (D.mark j)) x
  have e : μ * ((11/10)*miss (D.mark i) x - 1) ≤ D.creditRate i x := by
    unfold creditRate μ
    by_cases hi : x (D.mark i) = 0
    · rw [show miss (D.mark i) x = 1 from ite_eq_left hi]
      linarith only [hm.2]
    rw [show miss (D.mark i) x = 0 from ite_eq_right hi]
    linarith only [hm.1]
  let Y := ind (D.value l d ∈ D.L x s (D.ht i))
  have hc := mul_le_mul_of_nonneg_right e (show 0 ≤ Y from ind_nonneg _)
  simp only [factor,rebate,ite_eq_left (D.mark_lower i),D.turn_eq]
  dsimp only [μ,Y] at hc
  linarith only [hc,mul_le_mul_of_nonneg_left hp.1 h0, mul_le_mul_of_nonneg_left hp.2 h0]
end Reservations.Selection.System
#print axioms Reservations.Selection.System.rebate_bound
