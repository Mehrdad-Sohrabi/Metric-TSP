import Reservations.TransferSourceCases
import Reservations.PaperSourceBelow

/-!
# The lower mask law for a triple at the upper donor

At equal slot and mark top the residual row is below the lower donor.
Its observed bit must be one on the B panel. Removing the three
independent high pivots leaves that one inhomogeneous equation, the
lower donor's zero mark, and a free choice of all lower coins.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 1700000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}

theorem row_ne_mark (hh : D.Distinct) {j : J} (q : D.SinglePair j) :
    row q ≠ D.mark q.i := by
  intro h
  unfold row at h
  apply hh.sep q.k q.i (!q.b)
  calc
    D.mark q.k = D.mark q.i + D.value q.i q.b := by
      rw [←h,add_assoc,double_zero,add_zero]
    _ = _ := by rw [add_comm,D.mark_partner]

theorem mixed_pair (reg : D.Regular) {a d : A} (ha : D.Below D.n a) (hd : D.Below D.n d)
    (na : a ≠ 0) (nd : d ≠ 0) (ne : a ≠ d) :
    D.E 0 (fun x => (1 - miss a x) * miss d x) = 1/4 := by
  have h (x : Mask A) : (1 - miss a x) * miss d x =
      (1 + char d x - char a x - char (a+d) x)/4 := by
    rw [miss_char,miss_char,char_add]
    ring
  have neq : a+d ≠ 0 := fun e => ne (add_right_cancel (e.trans (double_zero _).symm))
  have h₁ := D.fair_nonzero reg.complete (D.below_add ha hd) neq
  have h₂ := D.fair_nonzero reg.complete ha na
  have h₃ := D.fair_nonzero reg.complete hd nd
  unfold coeff at h₁ h₂ h₃
  rw [funext h,D.E_div]
  simp only [D.E_sub,D.E_add,D.E_const,h₁,h₂,h₃,add_zero,sub_zero]

theorem row_miss {j : J} (q : D.SinglePair j) (x : Mask A) (h : x (D.value q.i q.b) = 1) :
    miss (D.mark q.k) x = 1 - miss (row q) x := by
  rcases binary (x (D.mark q.k)) with e|e <;>
    norm_num [row,map_add,miss,ind,h,e,double_zero]

variable [Fintype J]
def TrianglesNeed {Z : D.Family} (w : OwnerPlan Z) : Prop :=
  ∀ k x s, number (Z k).code = 0 → D.TripleEvent x s k → w.zeroNeed k x s = 1

theorem triple_full (reg : D.Regular) (hh : D.Distinct) (Z : D.Family)
    (w : OwnerPlan Z) (hw : NeedsReadable w) (ht : TrianglesNeed w) {j : J}
    (q : D.SinglePair j) (h0 : number (Z q.k).code = 0) {x : Mask A} {s : J → Bool}
    (act : x (D.mark q.k) = 0) (neg : s q.k ≠ q.c)
    (high : D.TripleEvent x s q.k) : 1 ≤ w.src j q.k q.c x s := by
  obtain ⟨no,hp⟩ := code_zero_empty h0
  set C' := decide (x (D.value q.k q.c) = 0)
  have hsrc := src_ge_fee_zero reg hh Z w hw (l:=j) (i:=q.k) q.c C' q.below h0 act rfl neg
  have lo := w.zeroBudget q.k no hp q.c C'
  have hi : (1/2 : ℝ) ≤ D.stageMean q.k q.c C' false (fun _ _ => 1) := by
    rw [stage_one reg hh (Z q.k) q.c C']
    norm_num
  have hb := (D.extend_bounds (fun x s => (w.zeroRange q.k x s).2) lo hi x s).1
  exact le_trans (ht q.k x s h0 high).symm.le (hb.trans hsrc)

theorem stage_row_B (reg : D.Regular) (hh : D.Distinct) {j : J}
    (q : D.SinglePair j) (hpc : ¬ D.pairedChild j)
    (hlo : D.Below (D.ht q.i) (row q)) (Y : Draw J A)
    (hy : D.Readable (D.ht q.i) (fun x s => miss (D.mark q.i) x * Y x s))
    (b C : Bool) :
    D.stageMean j b C false (fun x s => (Profile.single q).event 33 x s * Y x s) =
      1/8 * D.mean (fun x s => (1 - miss (row q) x) * (miss (D.mark q.i) x * Y x s)) := by
  have e3 := q.earlier
  have e4 := q.below
  have hr : D.HighRows (D.ht q.i) ![D.value q.i q.b,D.value q.k q.c,D.value j b] :=
    highRows3 (D.top q.i q.b) (D.top q.k q.c) (D.top j b) e3 e4 (D.bound j) le_rfl
  have hj : ∀ t, D.ht q.i ≤ D.ht (![q.k,j,q.i] t) := by
    intro t
    fin_cases t <;> simp <;> omega
  let H : Draw J A := fun x s =>
    donorHigh q b C false (observe ![D.value q.i q.b,D.value q.k q.c,D.value j b] x)
      (s ∘ ![q.k,j,q.i])
  have hm {W : Draw J A} (hw : D.Readable (D.ht q.i) W) :
      D.mean (fun x s => W x s * H x s) = D.mean W * D.mean H :=
    D.mean_mul_readable hw hr ![q.k,j,q.i] (inj_kji3 q) hj (donorHigh q b C false)
  let f : Draw J A := fun x _ => (1 - miss (row q) x) * miss (D.mark q.i) x
  let g : Draw J A := fun x s => (1 - miss (row q) x) * (miss (D.mark q.i) x * Y x s)
  have l : D.Readable (D.ht q.i) (fun x (_ : J → Bool) => 1 - miss (row q) x) :=
    (Readable.mask hlo).comp (fun y => 1 - ind (y = 0))
  have m : D.Readable (D.ht q.i) (fun x (_ : J → Bool) => miss (D.mark q.i) x) :=
    (Readable.mask (D.mark_lower q.i)).comp (fun y => ind (y = 0))
  have rf : D.Readable (D.ht q.i) f := l.comp₂ m (fun a c => a*c)
  have rg : D.Readable (D.ht q.i) g := l.comp₂ hy (fun a c => a*c)
  have mf : D.mean f = 1/4 := by
    unfold f
    rw [D.mean_ignore]
    exact mixed_pair reg (fun n hn => hlo n ((D.bound q.i).le.trans hn))
      (D.mark_below q.i) (row_nz q hh) (hh.nz q.i) (row_ne_mark hh q)
  have e : (fun x s => D.stage j b C false x s * (Profile.single q).event 33 x s) =
      fun x s => f x s * H x s := by
    funext x s
    have h : D.stage j b C false x s * (Profile.single q).event 33 x s =
        miss (D.mark q.k) x * miss (D.mark q.i) x * H x s := stage_donor_split hh q b C false x s
    rw [h]
    by_cases hx : x (D.value q.i q.b) = 1
    · rw [row_miss q x hx]
    have hz : H x s = 0 := by simp [H,donorHigh,jbHigh,observe,hx,ind]
    rw [hz,mul_zero,mul_zero]
  have freq := (Profile.single q).type1_freq reg hh (code_single q hpc) b C false 33 (by decide)
  unfold stageMean at freq ⊢
  rw [e,hm rf,mf] at freq
  have mh : D.mean H = 1/64 := by linarith only [freq]
  have eq : (fun x s => D.stage j b C false x s * ((Profile.single q).event 33 x s * Y x s)) =
      fun x s => g x s * H x s := by
    funext x s
    rw [← mul_assoc,congrFun (congrFun e x) s]
    unfold f g
    ring
  rw [eq,hm rg,mh]
  change 8 * (D.mean g * (1/64)) = 1/8 * D.mean g
  ring

end Reservations.Selection.System.Transfer
