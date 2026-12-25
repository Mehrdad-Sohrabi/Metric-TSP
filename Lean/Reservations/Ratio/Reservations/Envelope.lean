import Reservations.DonorTest

/-!
# The exact reimbursement needed at a child

Only the decreased parent slot occurs in the B inequality. In the C
inequality the parent's increase offsets part of the desired saving.
The source at the lower slot may be used in either case.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity
open scoped Classical
set_option maxHeartbeats 1350000

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A} [Fintype J]
  {j i k : J} {p : D.Profile j} {x : Mask A} {s : J → Bool} {b c : Bool}
  (Z : D.Family) (v : Statements Z)

structure Support : Prop where
  sources : ∀ (j : J) (t : SingleSources (Z j)), v j = .single t →
    ∀ (x : Mask A) (s : J → Bool) (i k : J) (b c : Bool),
    x (D.mark j) = 0 → D.ht k < D.ht i →
    D.mark j = D.value i b + D.value k c →
    5/6*(t.excessC x s+t.excessB x s) ≤ surplus Z v i b x s + surplus Z v k c x s
  child : ∀ j (P : D.Doubled j), Z j = .double P →
    ∀ (t : SingleSources (Z P.i)), v P.i = .single t →
    ∀ (x : Mask A) (s : J → Bool) (k : J) (b c : Bool),
    x (D.mark j) = 0 → D.mark j = D.value P.i b+D.value k c → s P.i ≠ b →
    let cov := (v j).payment x s+surplus Z v k c x s
    ((Z P.i).item x s |>.key) = 33 → 5/6*t.rebateB b false x s ≤ cov
  rebate : ∀ j (P : D.Doubled j), Z j = .double P →
    ∀ (t : SingleSources (Z P.i)), v P.i = .single t →
    ∀ (x : Mask A) (s : J → Bool) (k : J) (b c : Bool),
    x (D.mark j) = 0 → D.mark j = D.value P.i b+D.value k c → s P.i ≠ b →
    let cov := (v j).payment x s+surplus Z v k c x s
    ((Z P.i).item x s |>.key) = 55 → 5/6*(t.rebateC b true x s-1) ≤ cov

theorem spread_B (t : SingleSources (Z i)) (hv : v i = .single t)
    (hk : ((Z i).item x s).key = 33)
    (ha : x (D.mark i) = 0) (hb : x (D.value i b) = 1) (hn : s i ≠ b) :
    spread Z v i b x s = -(5/6)*t.rebateB b false x s := by
  have hm : t.raise b false x s = 0 := by
    unfold SingleSources.raise extendFee
    have h := t.need_range false x s
    norm_num [Profile.eligible,ind,hk,Signed.Table.identical] at h
    have he : t.need false x s = 0 := by linarith only [h]
    norm_num [he,Profile.eligible,ind,hk,Signed.Table.identical]
  rw [shift_floor Z v ha,hv]
  simp [Settlement.cost,Settlement.inc,SingleSources.inc,hb,hn,hm]

theorem spread_C (t : SingleSources (Z i)) (hv : v i = .single t)
    (hk : ((Z i).item x s).key = 55)
    (ha : x (D.mark i) = 0) (hb : x (D.value i b) = 0) (hn : s i ≠ b) :
    spread Z v i b x s = 5/6*(1-t.rebateC b true x s) := by
  have hm : t.raise b true x s = 0 := by
    unfold SingleSources.raise extendFee
    have h := t.need_range true x s
    norm_num [Profile.eligible,ind,hk,Signed.Table.identical] at h
    have he : t.need true x s = 0 := by linarith only [h]
    norm_num [he,Profile.eligible,ind,hk,Signed.Table.identical]
  have h₁ := t.rangeB x s
  norm_num [Profile.event,ind,hk] at h₁
  have h₂ : t.rebateB b true x s = 0 := by
    linarith only [h₁,t.rebateB_limits b true x s]
  rw [shift_floor Z v ha,hv]
  simp [Settlement.cost,Settlement.inc,SingleSources.inc,hb,hn,hm,h₂,Profile.event,ind,hk]

theorem plain_nonnegative (P : D.Doubled j) (hz : Z j = Profile.double P)
    (big : 200 ≤ number (Z P.i).code) (x : Mask A) (s : J → Bool) :
    0 ≤ (v j).payment x s := by
  have he : number (Z j).code/10%10 = number (Z P.i).code/100 := by
    rw [hz,P.index,Profile.kind_eq]
  have lo := ((Z j).number_double).mpr P.double
  cases v j with
  | zero a => have h := a.layout; omega
  | single a => have h := a.layout; omega
  | child a => have h := a.layout; omega
  | plain _ _ => simp [Settlement.payment,Settlement.cost,Settlement.inc]

theorem plain_spread (hi : 200 ≤ number (Z i).code) (lo : number (Z i).code < 300)
    (x : Mask A) (s : J → Bool) (b : Bool) : 0 ≤ spread Z v i b x s := by
  by_cases ha : x (D.mark i) = 0
  swap
  · rw [spread,firm,inactive_settled _ _ _ _ _ _ ha]
    exact sub_nonneg.mpr (payment_ge _ _ _ _ _ _)
  rw [shift_floor Z v ha]
  cases v i with
  | zero a => have h := a.layout; omega
  | single a => have h := a.layout; omega
  | child a => have h := a.layout; omega
  | plain _ _ => exact le_rfl

end Reservations.Selection.System
#print axioms Reservations.Selection.System.spread_B
#print axioms Reservations.Selection.System.spread_C
