import Reservations.TransferJointSigns

/-!
# Exact expected lower estimate on the paired panel
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.Joint
open Finset Parity LocalBits Classical
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {j : J} {q : D.SinglePair j}

theorem sign_eq (x : Mask A) (a : A) : (sign (x a) : ℝ) = char a x := by
  simp [sign,char]

theorem lift_poly (p : Pattern) (x : Mask A) (c z H K T : A) :
    poly p (fun a => char a x) c z H K T =
      ((poly p sign (x c) (x z) (x H) (x K) (x T) : ℤ) : ℝ) := by
  cases p <;> simp only [poly] <;> push_cast <;> simp only [← map_add,sign_eq]

namespace Frame
variable (g : Frame q) (reg : D.Regular) (hh : D.Distinct)

theorem slot_zero (x : Mask A) (ak : x (D.mark q.k) = 0) (ai : x (D.mark q.i) = 0) :
    x g.v = 0 := by rw [v,← g.eq,map_add,ak,ai,zero_add]

include hh in
theorem floor_int (x : Mask A) (hv : x g.v = 0) :
    poly g.pattern sign (x g.c) (x g.z) (x g.H) (x g.K) (x g.T) ≤
      16 * (raw g.pattern (x g.c) (x g.z) (x g.H) (x g.K) (x g.T) : ℤ) := by
  by_cases e : g.p.i = g.r.i
  · have k : g.K = g.H := by rw [H,K,e]
    rw [show g.pattern = .cz from ite_eq_left e,k,g.same_cz hh e,map_add]
    exact pair_cz _ _ _
  by_cases f : g.M = g.p.i
  · have h : g.T = g.H := by rw [T,H,f]
    rw [show g.pattern = .bc from by simp [pattern,e,f],h,g.same_bc hh f,map_add,hv,add_zero]
    exact pair_bc _ _ _
  by_cases h : g.M = g.r.i
  · have k : g.T = g.K := by rw [T,K,h]
    rw [show g.pattern = .bz from by simp [pattern,e,Ne.symm e,h],k,
      g.same_bz hh h,map_add,hv,add_zero]
    exact pair_bz _ _ _
  rw [show g.pattern = .apart from by simp [pattern,e,f,h]]
  exact apart _ _ _ _ _

include reg hh in
theorem floor_mean [Fintype J] :
    g.quota / 1024 ≤ D.mean g.weighted := by
  let P : Mask A → ℝ := fun x => poly g.pattern (fun a => char a x) g.c g.z g.H g.K g.T
  have h (x : Mask A) (_ : J → Bool) :
      miss (D.mark q.k) x * miss (D.mark q.i) x * P x ≤
      miss (D.mark q.k) x * miss (D.mark q.i) x * (16 * g.total x) := by
    by_cases ak : x (D.mark q.k) = 0
    · by_cases ai : x (D.mark q.i) = 0
      · simp only [miss,ind,ite_eq_left ak,ite_eq_left ai,one_mul,P,lift_poly,total]
        exact_mod_cast g.floor_int hh x (g.slot_zero x ak ai)
      simp [miss,ind,ai]
    simp [miss,ind,ak]
  have a := D.mean_mono h
  rw [D.mean_ignore,D.mean_ignore] at a
  change slice q P ≤ slice q (fun x => 16 * g.total x) at a
  have l : g.quota / 4 ≤ slice q P := g.certified reg hh
  rw [slice_mul] at a
  rw [g.counted hh]
  linarith only [l,a]

def payout : Draw J A := fun x s => (g.score x s : ℝ) / 2

theorem early : D.Readable (D.ht q.i) (fun x s => miss (D.mark q.i) x * g.payout x s) := by
  have b := g.lo
  have c := Readable.mask (D:=D) (a:=g.c) (n:=D.ht q.i)
    (fun _ t => g.lowC _ (b.le.trans t))
  have z := Readable.mask (D:=D) (a:=g.z) (n:=D.ht q.i)
    (fun _ t => g.lowZ _ (b.le.trans t))
  have h := Readable.mask (D:=D) (a:=g.H) (n:=D.ht q.i)
    (fun _ t => g.lowH _ (b.le.trans t))
  have k := Readable.mask (D:=D) (a:=g.K) (n:=D.ht q.i)
    (fun _ t => g.lowK _ (b.le.trans t))
  have t := Readable.mask (D:=D) (a:=g.T) (n:=D.ht q.i)
    (fun _ t => g.lowT _ (b.le.trans t))
  have l := Readable.coin (D:=D) (g.p.earlier.trans b)
  have r := Readable.coin (D:=D) (g.rz.trans b)
  have u := Readable.coin (D:=D) b
  have m := Readable.coin (D:=D) (g.short.trans b)
  have flags := (u.comp₂ l Prod.mk).comp₂ (r.comp₂ m Prod.mk) Prod.mk
  have rows := ((c.comp₂ z Prod.mk).comp₂ (h.comp₂ k Prod.mk) Prod.mk).comp₂ t Prod.mk
  have e : D.Readable (D.ht q.i) g.payout := rows.comp₂ flags (fun a f =>
    (step a.1.1.1 a.1.1.2 a.1.2.1 a.1.2.2 a.2 (decide (f.1.1 = g.p.c))
      (decide (f.1.2 = g.p.b)) (decide (f.2.1 = g.r.b)) (decide (f.2.2 = g.d)) : ℝ) / 2)
  exact ((readable_markZero (D:=D) (i:=q.i) le_rfl).comp ind).comp₂ e (· * ·)

include reg hh in
theorem on_stage [Fintype J] (hpc : ¬D.pairedChild j) (b C z : Bool) :
    g.quota / 16384 ≤ D.stageMean j b C (if z then !C else false)
      (fun x s => (Profile.single q).event (if z then 55 else 33) x s * g.payout x s) := by
  have low : D.Below (D.ht q.i) (D.mark q.k) := fun _ t => g.left.1 _ (g.lo.trans_le t)
  have e : (fun x s => miss (D.mark q.k) x * (miss (D.mark q.i) x * g.payout x s)) =
      fun x s => 1/2 * g.weighted x s := by
    funext x s
    unfold payout weighted
    ring
  rw [stage_below reg hh q hpc low g.payout g.early b C z,e,D.mean_mul]
  linarith only [g.floor_mean reg hh]

end Frame
end Reservations.Selection.System.Transfer.Joint
#print axioms Reservations.Selection.System.Transfer.Joint.Frame.on_stage
