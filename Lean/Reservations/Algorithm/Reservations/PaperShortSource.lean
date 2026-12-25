import Reservations.PaperShortMask

/-!
# Clipping once on the short upper panel

On a full regime the lower payment counts exactly once. The half
payment of the upper positive B witness can be added only outside
that regime. The exact overlap makes the same-owner case explicit.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ShortPanel
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 1800000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {j : J} {q : D.SinglePair j} {p : D.SinglePair q.k} (S : ShortPanel q p)

def overlap := D.E 0 (fun x => (1 - miss (row q) x) * (miss (D.mark q.i) x *
  (ind (S.cover x) * miss (D.mark p.i) x)))

variable [Fintype J]

theorem overlap_cap (reg : D.Regular) (hh : D.Distinct) (pk : p.k = q.i) :
    S.overlap ≤ 1/16 := by
  rw [overlap,←S.full_B reg hh pk,←D.mean_ignore,←D.mean_ignore]
  apply D.mean_mono
  intro x s
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (miss_bounds _ _).2)
  apply mul_le_mul_of_nonneg_left _ (miss_bounds _ _).1
  exact mul_le_of_le_one_right (ind_nonneg _) (miss_bounds _ _).2

theorem plain_full (reg : D.Regular) (hh : D.Distinct)
    (Z : D.Family) (w : OwnerPlan Z) (hw : NeedsReadable w) (hfr : FullRegimeNeed w)
    (pk : p.k = q.i) (no : ¬D.Represented (D.mark q.i))
    {x : Mask A} {s : J → Bool} {k : ℕ} (t : k = 55 ∨ k = 33)
    (a : ((Profile.single q).item x s).key = k) (y : S.cover x) :
    1 ≤ panelExcess (Profile.single q) k (w.src j q.k q.c) (w.src j q.i q.b) x s := by
  have act : x (D.mark q.i) = 0 ∧ s q.i ≠ q.b := by
    rcases t with rfl|rfl
    · obtain ⟨on,_,n⟩ := symbol_five.mp ((key55_iff q x s).mp a).1
      exact ⟨on,n⟩
    obtain ⟨on,_,n⟩ := symbol_three.mp ((key33_iff q x s).mp a).1
    exact ⟨on,n⟩
  have f : x (D.mark q.i + D.value S.k S.d) = 0 := by rw [map_add,act.1,y.2,zero_add]
  have pay := src_lower_one reg hh Z w hw hfr q S.d (S.lower_top pk) (no_code no) act.1 act.2 f y.1
  unfold panelExcess Profile.event
  rw [ind_oneP a,one_mul]
  exact le_min le_rfl (le_add_of_nonneg_of_le (w.src_range _ _ _ _ _).1 pay)

theorem plain_C (reg : D.Regular) (hh : D.Distinct)
    (Z : D.Family) (w : OwnerPlan Z) (hw : NeedsReadable w) (hfr : FullRegimeNeed w)
    (hpc : ¬D.pairedChild j) (top : D.Top (D.ht q.i) (D.mark q.k))
    (pk : p.k = q.i) (hp : Z q.k = .single p)
    (no : ¬D.Represented (D.mark q.i))
    (hα : (w.numbers j).α ≤ 352 ∨ (w.numbers j).α ≤ 384 ∧ p.i = S.t)
    (b C : Bool) : cSide w q b C := by
  let Y : Draw J A := fun x _ => ind (S.cover x)
  have lower : OffersPartner w q p true Y := by
    intro x s e _ _
    by_cases c : S.cover x
    · exact (ind_le_one _).trans (S.plain_full reg hh Z w hw hfr pk no (.inl rfl) e c)
    exact (ind_zeroP c).le.trans (mul_nonneg (ind_nonneg _) (le_min zero_le_one
      (add_nonneg (w.src_range _ _ _ _ _).1 (w.src_range _ _ _ _ _).1)))
  have h := partner_base_C reg hh Z w q hpc top p pk hp Y (S.read pk) (fun _ _ => rfl) lower b C
  unfold Y at h
  unfold cSide Totals.takeC
  rcases hα with small|⟨big,same⟩
  · linarith only [small,h,S.amount_C reg hh pk]
  linarith only [big,h,S.amount_C_shared reg hh pk same]

theorem stage_cover (reg : D.Regular) (hh : D.Distinct)
    (hpc : ¬D.pairedChild j) (top : D.Top (D.ht q.i) (D.mark q.k))
    (pk : p.k = q.i) (b C : Bool) :
    D.stageMean j b C false (fun x s => (Profile.single q).event 33 x s * ind (S.cover x)) =
      1/128 ∧
    D.stageMean j b C false (fun x s => (Profile.single q).event 33 x s *
      (ind (S.cover x) * miss (D.mark p.i) x)) = 1/8 * S.overlap := by
  have lo : D.Below (D.ht q.i) (row q) := D.translate _ top _
  have pi := p.earlier
  rw [pk] at pi
  have read (i : J) (hi : D.ht i ≤ D.ht q.i) :
      D.Readable (D.ht q.i) (fun x (_ : J → Bool) => miss (D.mark i) x) :=
    (Readable.mask (show D.Below (D.ht q.i) (D.mark i) from
      fun n hn => D.mark_lower i n (hi.trans hn))).comp (fun a => ind (a=0))
  constructor
  · rw [stage_row_B reg hh q hpc lo (fun x _ => ind (S.cover x))
      ((read q.i le_rfl).comp₂ (S.read pk) (fun a c => a*c)),D.mean_ignore,S.full_B reg hh pk]
    norm_num
  rw [stage_row_B reg hh q hpc lo (fun x _ => ind (S.cover x) * miss (D.mark p.i) x)
    ((read q.i le_rfl).comp₂ ((S.read pk).comp₂ (read p.i pi.le) (fun a c => a*c))
      (fun a c => a*c)),D.mean_ignore]
  rfl

theorem plain_B_estimate (reg : D.Regular) (hh : D.Distinct)
    (Z : D.Family) (w : OwnerPlan Z) (hw : NeedsReadable w) (hfr : FullRegimeNeed w)
    (hpc : ¬D.pairedChild j) (top : D.Top (D.ht q.i) (D.mark q.k))
    (pk : p.k = q.i) (hp : Z q.k = .single p)
    (no : ¬D.Represented (D.mark q.i)) (b C : Bool) :
    3/128 - S.overlap / 16 ≤
      2 * D.stageMean j b C false
        (panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b)) := by
  have pi := p.earlier
  rw [pk] at pi
  have pj := D.ht_ne (pi.trans (q.earlier.trans q.below))
  let X := panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b)
  let E := (Profile.single q).event 33
  let W := miss (D.mark p.i)
  have step (x : Mask A) (s : J → Bool) :
      2 * (E x s * ind (S.cover x)) +
      1/2 * (E x s * W x - E x s * (ind (S.cover x) * W x)) ≤ X x s + X x (flip p.i s) := by
    have nn := add_nonneg (jb_nonnegative Z w q x s) (jb_nonnegative Z w q x (flip p.i s))
    by_cases a : ((Profile.single q).item x s).key = 33
    · have a' := jb_flip q pi x s a
      rw [show E x s = 1 from ind_oneP a,one_mul,one_mul,one_mul]
      by_cases y : S.cover x
      ·
        rw [ind_oneP y,one_mul,sub_self,mul_zero,add_zero,mul_one]
        exact (show (2:ℝ) ≤ 1+1 by norm_num).trans
          (add_le_add (S.plain_full reg hh Z w hw hfr pk no (.inr rfl) a y)
            (S.plain_full reg hh Z w hw hfr pk no (.inr rfl) a' y))
      rw [ind_zeroP y,zero_mul,sub_zero,mul_zero,zero_add]
      by_cases on : x (D.mark p.i) = 0
      · rw [show W x = 1 from ind_oneP on,mul_one]
        by_cases pos : s p.i = p.b
        · exact le_add_of_le_of_nonneg (partner_B_pay Z w q p pk hp x s a on pos)
            (jb_nonnegative Z w q _ _)
        have pos' : flip p.i s p.i = p.b := by simpa only [flip,↓reduceIte] using bool_shift _ _ pos
        exact le_add_of_nonneg_of_le (jb_nonnegative Z w q _ _)
          (partner_B_pay Z w q p pk hp x _ a' on pos')
      rw [show W x = 0 from ind_zeroP on,mul_zero]
      exact nn
    rw [show E x s = 0 from ind_zeroP a]
    simp only [mul_zero,zero_mul,sub_zero,add_zero]
    exact nn
  have main := D.stage_mono j b C false step
  rw [D.stage_add,D.stage_mul,D.stage_mul,D.stage_sub,D.stage_add,stage_flip pj.symm b C false X] at main
  unfold E W X at main
  obtain ⟨a,c⟩ := S.stage_cover reg hh hpc top pk b C
  have m := (partner_mask_mean reg hh q hpc top p b C).2
  linarith only [main,a,c,m]

include S in
theorem plain_B (reg : D.Regular) (hh : D.Distinct)
    (Z : D.Family) (w : OwnerPlan Z) (hw : NeedsReadable w) (hfr : FullRegimeNeed w)
    (hpc : ¬D.pairedChild j) (top : D.Top (D.ht q.i) (D.mark q.k))
    (pk : p.k = q.i) (hp : Z q.k = .single p)
    (no : ¬D.Represented (D.mark q.i)) (hβ : (w.numbers j).β ≤ 80)
    (b C : Bool) : bSide w q b C := by
  have h := S.plain_B_estimate reg hh Z w hw hfr hpc top pk hp no b C
  unfold bSide Totals.takeB
  linarith only [h,S.overlap_cap reg hh pk,hβ]

end Reservations.Selection.System.Transfer.ShortPanel
