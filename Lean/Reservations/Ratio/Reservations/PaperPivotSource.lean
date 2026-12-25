import Reservations.PaperPivotTable

/-!
# Two homogeneous lower tests and a sign pairing

For a represented lower donor whose mark has earlier top than w,
the lower payment does not depend on the orientation of w. Two more
zero tests cost at most a factor four in J_C. Pairing the relevant
orientations then gives the required 1/64 mixed payment.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 1700000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J} {q : D.SinglePair j} {p : D.SinglePair q.k}

theorem partner_extra_zero (reg : D.Regular) (hh : D.Distinct) (pk : p.k = q.i)
    {u v : A} (hu : D.Below D.n u) (hv : D.Below D.n v) :
    1/32 ≤ PartnerAmount q p true (fun x _ => ind (x u = 0 ∧ x v = 0)) := by
  have low : D.Below D.n (row q) := D.below_add (D.mark_below _) (D.value_below _ _)
  have base := late_partner_mask reg hh q pk
  have h := D.E_halving_three reg.complete low (D.mark_below q.i) (D.mark_below p.i) hu
  have g := mask_four_half reg low (D.mark_below q.i) (D.mark_below p.i) hu hv
  simp only [PartnerAmount,↓reduceIte]
  rw [D.mean_ignore]
  simp_rw [ind_and,←mul_assoc]
  simp_rw [←mul_assoc] at base
  unfold miss at base h g ⊢
  linarith only [base,h,g]

theorem partner_sign_zero (reg : D.Regular) (hh : D.Distinct) (pk : p.k = q.i)
    {u v : A} (hu : D.Below D.n u) (hv : D.Below D.n v)
    (Y : Draw J A) (flip₀ : (J → Bool) → (J → Bool))
    (preserve : ∀ f : Draw J A, D.mean (fun x s => f x (flip₀ s)) = D.mean f)
    (pair : ∀ x s, ind (x u = 0 ∧ x v = 0) ≤ Y x s + Y x (flip₀ s)) :
    1/64 ≤ PartnerAmount q p true Y := by
  let f : Draw J A := fun x s => miss (row q) x *
    (miss (D.mark q.i) x * (miss (D.mark p.i) x * Y x s))
  have step (x : Mask A) (s : J → Bool) :
      miss (row q) x * (miss (D.mark q.i) x * (miss (D.mark p.i) x *
        ind (x u = 0 ∧ x v = 0))) ≤ f x s + f x (flip₀ s) := by
    unfold f
    rw [←mul_add,←mul_add,←mul_add]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pair x s) (miss_bounds _ _).1) (miss_bounds _ _).1)
      (miss_bounds _ _).1
  have point := D.mean_mono step
  rw [D.mean_add,preserve] at point
  have base := partner_extra_zero reg hh pk hu hv
  simp only [PartnerAmount,↓reduceIte] at base ⊢
  unfold f at point
  linarith only [base,point]

theorem pivot_double_C (reg : D.Regular) (hh : D.Distinct)
    (Z : D.Family) (w : OwnerPlan Z) (hpc : ¬D.pairedChild j)
    (top : D.Top (D.ht q.i) (D.mark q.k)) (pk : p.k = q.i) (hp : Z q.k = .single p)
    (lo : D.Below (D.ht p.i) (D.mark q.i))
    (P : D.Doubled q.i) (hz : Z q.i = .double P)
    (hα : (w.numbers j).α ≤ 336) (b C : Bool) : cSide w q b C := by
  let M := fun x : Mask A => ind (x (D.value P.k P.b) = 0 ∧ x (D.value P.l P.c) = 0)
  let Y : Draw J A := fun x s => M x * pivotPay P q.b x s
  have pi := D.lower_top (D.repr_top _ _ P.lt P.left) lo
  have read : D.Readable (D.ht q.i) Y := by
    have a := (readable_value (D:=D) P.k P.b).mono (P.lt.trans P.top)
    have c := (readable_value (D:=D) P.l P.c).mono (P.lt'.trans P.top)
    exact (a.comp₂ c Prod.mk).comp₂ (pivotPay_read P q.b) (fun u v => ind (u.1=0 ∧ u.2=0) * v)
  have blind (x : Mask A) (s : J → Bool) : Y x (flip p.i s) = Y x s := by
    simp only [Y,pivotPay,flip,(D.ht_ne pi).symm,(D.ht_ne (P.lt.trans pi)).symm,
      (D.ht_ne (P.lt'.trans pi)).symm,↓reduceIte]
  have pair (x : Mask A) (s : J → Bool) : M x ≤ Y x s + Y x (pivotFlip P s) := by
    unfold Y
    rw [←mul_add]
    exact le_mul_of_one_le_right (ind_nonneg _) (pivot_pair P q.b x s)
  have amount := partner_sign_zero reg hh pk (D.value_below P.k P.b) (D.value_below P.l P.c)
    Y (pivotFlip P) (pivot_flip_mean P) pair
  have lower : OffersPartner w q p true Y := by
    intro x s e _ _
    have he : ((Profile.single q).item x s).key = 55 := e
    have pay := lower_source_point Z w q (.inl rfl) he
    rw [hz] at pay
    refine le_trans ?_ pay
    unfold Y M
    by_cases hit : x (D.value P.k P.b) = 0 ∧ x (D.value P.l P.c) = 0
    · rw [ind_oneP hit,one_mul,pivot_pay_eq P q.b ((key55_iff q x s).mp he).1 hit.1 hit.2]
    rw [ind_zeroP hit,zero_mul]
    exact (tableSource_range _ _).1
  have high := partner_base_C reg hh Z w q hpc top p pk hp Y read blind lower b C
  unfold cSide Totals.takeC
  linarith only [high,amount,hα]

theorem pivot_single_C (reg : D.Regular) (hh : D.Distinct)
    (Z : D.Family) (w : OwnerPlan Z) (hpc : ¬D.pairedChild j)
    (top : D.Top (D.ht q.i) (D.mark q.k)) (pk : p.k = q.i) (hp : Z q.k = .single p)
    (lo : D.Below (D.ht p.i) (D.mark q.i))
    (h : D.SinglePair q.i) (hz : Z q.i = .single h)
    (hα : (w.numbers j).α ≤ 336) (b C : Bool) : cSide w q b C := by
  let M := fun x : Mask A => ind (x (D.value h.k h.c) = 0 ∧ x (D.mark h.k) = 0)
  let G (x : Mask A) (s : J → Bool) := s h.k = h.c ↔ x (D.mark h.i) ≠ 0 ∨ s h.i = h.b
  let Y : Draw J A := fun x s => M x * ind (G x s)
  have pi := D.lower_top (D.repr_top _ _ h.earlier (h.pair.trans (add_comm _ _))) lo
  have read : D.Readable (D.ht q.i) Y := by
    have a := (readable_value (D:=D) h.k h.c).mono h.below
    have m := (readable_mark (D:=D) h.k).mono h.below.le
    have c := (readable_mark (D:=D) h.i).mono (h.earlier.trans h.below).le
    have y := Readable.coin (D:=D) h.below
    have z := Readable.coin (D:=D) (h.earlier.trans h.below)
    exact (a.comp₂ m Prod.mk).comp₂ (y.comp₂ (c.comp₂ z Prod.mk) Prod.mk)
      (fun u v => ind (u.1=0 ∧ u.2=0) * ind (v.1=h.c ↔ v.2.1 ≠ 0 ∨ v.2.2=h.b))
  have blind (x : Mask A) (s : J → Bool) : Y x (flip p.i s) = Y x s := by
    simp only [Y,G,flip,(D.ht_ne pi).symm,(D.ht_ne (h.earlier.trans pi)).symm,↓reduceIte]
  have pair (x : Mask A) (s : J → Bool) : M x ≤ Y x s + Y x (flip h.k s) := by
    have point (a b : Bool) (P : Prop) : ind (a=b ↔ P) + ind ((!a)=b ↔ P) = 1 := by
      cases a <;> cases b <;> by_cases e : P <;> simp [ind,e]
    simp only [Y,G,flip,(D.ht_ne h.earlier).symm,↓reduceIte,←mul_add,point,mul_one,le_refl]
  have amount := partner_sign_zero reg hh pk (D.value_below h.k h.c) (D.mark_below h.k)
    Y (flip h.k) (D.mean_flip h.k) pair
  have lower : OffersPartner w q p true Y := by
    intro x s e _ _
    have he : ((Profile.single q).item x s).key = 55 := e
    have pay := lower_source_point Z w q (.inl rfl) he
    rw [hz] at pay
    refine le_trans ?_ pay
    unfold Y M
    rw [ind_mul_ind]
    by_cases hit : (x (D.value h.k h.c) = 0 ∧ x (D.mark h.k) = 0) ∧ G x s
    · rw [ind_oneP hit]
      obtain ⟨⟨v,key⟩,a⟩ := hit
      have st := ((key55_iff q x s).mp he).1
      by_cases pos : s h.k = h.c
      · exact single_good_C h x s st key v pos (a.mp pos)
      have miss := mt a.mpr pos
      push Not at miss
      obtain ⟨m,b,_⟩ := symbol_five.mp st
      have u := (slot_pair h x m).trans v
      have l : D.symbol x s h.i h.b = 5 := symbol_five.mpr ⟨miss.1,u,miss.2⟩
      have k : D.symbol x s h.k h.c = 5 := symbol_five.mpr ⟨key,v,pos⟩
      simp only [Profile.read,singlePanel,m,l,k,(active_bit h.zero q.b m).trans b]
      exact source_C_full _ (single_layout h) _ (Or.inr (Or.inl rfl))
    rw [ind_zeroP hit]
    exact (tableSource_range _ _).1
  have high := partner_base_C reg hh Z w q hpc top p pk hp Y read blind lower b C
  unfold cSide Totals.takeC
  linarith only [high,amount,hα]

end Reservations.Selection.System.Transfer
