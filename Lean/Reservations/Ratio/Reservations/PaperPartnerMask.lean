import Reservations.PaperSourceOff

/-!
# The represented upper donor's witness bit

The upper representation must use the lower donor's other slot.
Consequently its lower witness w satisfies R=D₀+w. The mark of w
is independent of R and D₀, giving a conditional half in either panel.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 1700000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}

theorem row_zero_miss {j : J} (q : D.SinglePair j) (x : Mask A)
    (h : x (D.value q.i q.b) = 0) : miss (D.mark q.k) x = miss (row q) x := by
  simp [row,map_add,h,miss]

variable [Fintype J]
theorem stage_row_C (reg : D.Regular) (hh : D.Distinct) {j : J}
    (q : D.SinglePair j) (hpc : ¬ D.pairedChild j)
    (hlo : D.Below (D.ht q.i) (row q)) (Y : Draw J A)
    (hy : D.Readable (D.ht q.i) (fun x s => miss (D.mark q.i) x * Y x s))
    (b C : Bool) :
    D.stageMean j b C (!C) (fun x s => (Profile.single q).event 55 x s * Y x s) =
      1/8 * D.mean (fun x s => miss (row q) x * (miss (D.mark q.i) x * Y x s)) := by
  have e3 := q.earlier
  have e4 := q.below
  have hr : D.HighRows (D.ht q.i) ![D.value q.i q.b,D.value q.k q.c,D.value j b] :=
    highRows3 (D.top q.i q.b) (D.top q.k q.c) (D.top j b) e3 e4 (D.bound j) le_rfl
  have hj : ∀ t, D.ht q.i ≤ D.ht (![q.k,j,q.i] t) := by
    intro t
    fin_cases t <;> simp <;> omega
  let H : Draw J A := fun x s =>
    donorHigh q b C true (observe ![D.value q.i q.b,D.value q.k q.c,D.value j b] x)
      (s ∘ ![q.k,j,q.i])
  have hm {W : Draw J A} (hw : D.Readable (D.ht q.i) W) :
      D.mean (fun x s => W x s * H x s) = D.mean W * D.mean H :=
    D.mean_mul_readable hw hr ![q.k,j,q.i] (inj_kji3 q) hj (donorHigh q b C true)
  let f : Draw J A := fun x _ => miss (row q) x * miss (D.mark q.i) x
  let g : Draw J A := fun x s => miss (row q) x * (miss (D.mark q.i) x * Y x s)
  have l : D.Readable (D.ht q.i) (fun x (_ : J → Bool) => miss (row q) x) :=
    (Readable.mask hlo).comp (fun y => ind (y = 0))
  have m : D.Readable (D.ht q.i) (fun x (_ : J → Bool) => miss (D.mark q.i) x) :=
    (Readable.mask (D.mark_lower q.i)).comp (fun y => ind (y = 0))
  have rf : D.Readable (D.ht q.i) f := l.comp₂ m (fun a c => a*c)
  have rg : D.Readable (D.ht q.i) g := l.comp₂ hy (fun a c => a*c)
  have mf : D.mean f = 1/4 := by
    unfold f
    rw [D.mean_ignore]
    have hz := mixed_pair reg (fun n hn => hlo n ((D.bound q.i).le.trans hn))
      (D.mark_below q.i) (row_nz q hh) (hh.nz q.i) (row_ne_mark hh q)
    simp_rw [sub_mul,one_mul] at hz
    rw [D.E_sub,D.miss_mean,D.fair_mark hh reg.complete] at hz
    linarith only [hz]
  have e : (fun x s => D.stage j b C (!C) x s * (Profile.single q).event 55 x s) =
      fun x s => f x s * H x s := by
    funext x s
    have h : D.stage j b C (!C) x s * (Profile.single q).event 55 x s =
        miss (D.mark q.k) x * miss (D.mark q.i) x * H x s := stage_donor_split hh q b C true x s
    rw [h]
    by_cases hx : x (D.value q.i q.b) = 0
    · rw [row_zero_miss q x hx]
    have hz : H x s = 0 := by simp [H,donorHigh,jcHigh,observe,hx,ind]
    rw [hz,mul_zero,mul_zero]
  have freq := (Profile.single q).type1_freq reg hh (code_single q hpc) b C (!C) 55 (by decide)
  unfold stageMean at freq ⊢
  rw [e,hm rf,mf] at freq
  have mh : D.mean H = 1/64 := by linarith only [freq]
  have eq : (fun x s => D.stage j b C (!C) x s * ((Profile.single q).event 55 x s * Y x s)) =
      fun x s => g x s * H x s := by
    funext x s
    rw [← mul_assoc,congrFun (congrFun e x) s]
    unfold f g
    ring
  rw [eq,hm rg,mh]
  change 8 * (D.mean g * (1/64)) = 1/8 * D.mean g
  ring

theorem partner_mask_mean (reg : D.Regular) (hh : D.Distinct) {j : J}
    (q : D.SinglePair j) (hpc : ¬D.pairedChild j)
    (top : D.Top (D.ht q.i) (D.mark q.k)) (p : D.SinglePair q.k)
    (b C : Bool) :
    D.stageMean j b C (!C) (fun x s => (Profile.single q).event 55 x s *
      miss (D.mark p.i) x) = 1/64 ∧
    D.stageMean j b C false (fun x s => (Profile.single q).event 33 x s *
      miss (D.mark p.i) x) = 1/64 := by
  have lo : D.Below (D.ht q.i) (row q) := D.translate _ top _
  have eq : p.k = q.i :=
    D.inj (D.unique_top (D.repr_top _ _ p.earlier (p.pair.trans (add_comm _ _))) top)
  have pi := p.earlier
  rw [eq] at pi
  have hr := mark_row q eq
  have nz := row_nz q hh
  have hi : row q ≠ D.mark p.i := by
    intro he
    have h := cancel_right hr
    rw [he,add_comm,D.mark_partner] at h
    exact hh.sep _ _ _ h.symm
  have off : row q ≠ D.mark q.i + D.mark p.i := by
    intro he
    exact hh.sep _ _ _ (add_left_cancel (he.symm.trans hr))
  have ne : q.i ≠ p.i := D.ht_ne pi
  have full := D.disjoint_char reg.complete
    (show D.Below D.n (row q) from fun n hn => lo n ((D.bound q.i).le.trans hn))
    (D.mark_below q.i) (D.mark_below p.i) nz (hh.nz _) (hh.nz _)
    (row_ne_mark hh q) hi (fun h => ne (hh.inj h)) off
  simp_rw [mul_assoc] at full
  have low (i : J) (hi : D.ht i ≤ D.ht q.i) :
      D.Readable (D.ht q.i) (fun x (_ : J → Bool) => miss (D.mark i) x) :=
    (Readable.mask (show D.Below (D.ht q.i) (D.mark i) from
      fun l hl => D.mark_lower i l (hi.trans hl))).comp (fun y => ind (y=0))
  let Y : Draw J A := fun x _ => miss (D.mark p.i) x
  have hy : D.Readable (D.ht q.i) (fun x s => miss (D.mark q.i) x * Y x s) :=
    (low q.i le_rfl).comp₂ (low p.i pi.le) (fun a c => a*c)
  have c := stage_row_C reg hh q hpc lo Y hy b C
  have d := stage_row_B reg hh q hpc lo Y hy b C
  unfold Y at c d
  rw [c,d,D.mean_ignore,D.mean_ignore]
  simp_rw [sub_mul,one_mul]
  rw [D.E_sub,D.fair_two hh reg.complete ne,full]
  norm_num

end Reservations.Selection.System.Transfer
