import Reservations.TransferTight
import Reservations.PaperSourceOverlap

/-!
# Two disjoint ways to hit a common unmarked panel

The paired ticket needs only its mark and its coin. If another
index is assigned to a donor, that ticket can also hit when the
paired coin points the other way. The argument uses two homogeneous
mask tests, so the lower bound works with dependent rows.
-/

noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Classical
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j M t : J}

theorem stage_below (reg : D.Regular) (hh : D.Distinct) {j : J}
    (q : D.SinglePair j) (hpc : ¬ D.pairedChild j)
    (hlo : D.Below (D.ht q.i) (D.mark q.k)) (Y : Draw J A)
    (hy : D.Readable (D.ht q.i) (fun x s => miss (D.mark q.i) x * Y x s))
    (b C z : Bool) :
    D.stageMean j b C (if z then !C else false) (fun x s => (Profile.single q).event (if z then 55 else 33) x s * Y x s) =
      1/8 * D.mean (fun x s => miss (D.mark q.k) x * (miss (D.mark q.i) x * Y x s)) := by
  have e3 := q.earlier
  have e4 := q.below
  have hr : D.HighRows (D.ht q.i) ![D.value q.i q.b, D.value q.k q.c, D.value j b] :=
    highRows3 (D.top q.i q.b) (D.top q.k q.c) (D.top j b) e3 e4 (D.bound j) le_rfl
  have hj : ∀ t, D.ht q.i ≤ D.ht (![q.k, j, q.i] t) := by
    intro t
    fin_cases t <;> simp <;> omega
  let H : Draw J A := fun x s =>
    donorHigh q b C z (observe ![D.value q.i q.b,D.value q.k q.c,D.value j b] x)
      (s ∘ ![q.k, j, q.i])
  have hm {W : Draw J A} (hw : D.Readable (D.ht q.i) W) :
      D.mean (fun x s => W x s * H x s) = D.mean W * D.mean H :=
    D.mean_mul_readable hw hr ![q.k,j,q.i] (inj_kji3 q) hj (donorHigh q b C z)
  let f : Draw J A := fun x _ => miss (D.mark q.k) x * miss (D.mark q.i) x
  let g : Draw J A := fun x s => miss (D.mark q.k) x * (miss (D.mark q.i) x * Y x s)
  have low (a : A) (ha : D.Below (D.ht q.i) a) :
      D.Readable (D.ht q.i) (fun x (_ : J → Bool) => miss a x) :=
    (Readable.mask ha).comp (fun y => ind (y = 0))
  have rf : D.Readable (D.ht q.i) f :=
    (low _ hlo).comp₂ (low _ (D.mark_lower q.i)) (fun a c => a*c)
  have rg : D.Readable (D.ht q.i) g := (low _ hlo).comp₂ hy (fun a c => a*c)
  have mf : D.mean f = 1/4 := by
    have ne : q.k ≠ q.i := fun e => q.earlier.ne (congrArg D.ht e.symm)
    unfold f
    rw [D.mean_ignore,D.fair_two hh reg.complete ne]
  have e : (fun x s => D.stage j b C (if z then !C else false) x s * (Profile.single q).event (if z then 55 else 33) x s) =
      fun x s => f x s * H x s :=
    funext fun x => funext fun s => stage_donor_split hh q b C z x s
  have freq := (Profile.single q).type1_freq reg hh (code_single q hpc) b C (if z then !C else false) (if z then 55 else 33) (by cases z <;> decide)
  unfold stageMean at freq ⊢
  rw [e,hm rf,mf] at freq
  have mh : D.mean H = 1/64 := by linarith only [freq]
  have eq : (fun x s => D.stage j b C (if z then !C else false) x s * ((Profile.single q).event (if z then 55 else 33) x s * Y x s)) =
      fun x s => g x s * H x s := by
    funext x s
    rw [← mul_assoc,congrFun (congrFun e x) s]
    unfold f g
    ring
  rw [eq,hm rg,mh]
  change 8 * (D.mean g * (1/64)) = 1/8 * D.mean g
  ring

def hits {D : System I J A} (M t : J) (d e : Bool) : Draw J A := fun x s =>
  ind (x (D.mark M) = 0 ∧ s M = d) + ind (D.PositiveC x s t e ∧ s M = !d)

theorem hits_at {n : ℕ} (hM : D.ht M < n) (ht : D.ht t < n) (d e : Bool) :
    D.Readable n (hits (D:=D) M t d e) := by
  have a := ((readable_markZero (D:=D) hM.le).comp₂
    ((Readable.coin hM).comp (fun y => y = d)) And).comp ind
  have v := ((readable_positive ht e).comp₂
    ((Readable.coin hM).comp (fun y => y = !d)) And).comp ind
  exact a.comp₂ v (· + ·)

theorem hits_mass (reg : D.Regular) (hh : D.Distinct) (q : D.SinglePair j)
    (ne : t ≠ M) (d e : Bool) :
    5/64 ≤ D.mean (fun x s => miss (D.mark q.k) x *
      (miss (D.mark q.i) x * hits (D:=D) M t d e x s)) := by
  let r (x : Mask A) := miss (D.mark q.k) x * miss (D.mark q.i) x
  let X : Draw J A := fun x _ => r x * miss (D.mark M) x
  let Y : Draw J A := fun x _ => r x * miss (D.mark t) x * miss (D.value t e) x
  let Y' : Draw J A := fun x s => ind (s t = e) * Y x s
  have pair : D.E 0 r = 1/4 := D.fair_two hh reg.complete (fun e =>
    q.earlier.ne (congrArg D.ht e.symm))
  have a : 1/8 ≤ D.mean X := by
    rw [show D.mean X = D.E 0 (fun x => r x * miss (D.mark M) x) from D.mean_ignore _]
    have h := D.E_halving_two reg.complete (D.mark_below q.k) (D.mark_below q.i)
      (D.mark_below M)
    unfold r at *
    linarith only [h,pair]
  have g : 1/16 ≤ D.mean Y := by
    rw [show D.mean Y = D.E 0 (fun x => r x * miss (D.mark t) x * miss (D.value t e) x)
      from D.mean_ignore _]
    have h := D.E_halving_two reg.complete (D.mark_below q.k) (D.mark_below q.i)
      (D.mark_below t)
    have k := D.E_halving_three reg.complete (D.mark_below q.k) (D.mark_below q.i)
      (D.mark_below t) (D.value_below t e)
    unfold r at *
    linarith only [h,k,pair]
  have eq : (fun x s => miss (D.mark q.k) x *
      (miss (D.mark q.i) x * hits (D:=D) M t d e x s)) =
      (fun x s => ind (s M = d) * X x s + ind (s M = !d) * Y' x s) := by
    funext x s
    simp only [hits,PositiveC,X,Y',Y,r,miss,ind_and]
    ring
  have free : CoinFree M Y' := fun x s => by simp [Y',Y,flip,ne]
  have h : D.mean Y' = D.mean Y / 2 := coin_half D t e (f:=Y) (fun _ _ => rfl)
  rw [eq,D.mean_add,coin_half D M d (f:=X) (fun _ _ => rfl),coin_half D M (!d) free,h]
  linarith only [a,g]
end Reservations.Selection.System.Transfer
#print axioms Reservations.Selection.System.Transfer.hits_mass
