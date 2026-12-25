import Reservations.ManuscriptCreditSupport
import Reservations.OwnerStatements

/-!
# The donor inequalities reduce to the two exceptional keys

The reimbursements in Section 13 use only the first mask.
Estimates for the increasing selection pass are supplied separately.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity
open scoped Classical
set_option maxHeartbeats 1650000

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}

namespace Transfer
variable [Fintype J] {j i k : J} {x : Mask A} {s : J → Bool} {b c : Bool}
  {N : J → Totals}

theorem no_loss (p : D.Doubled j) (Z : D.Family) (v : Reimbursements Z N)
    (hh : D.Distinct) (act : x (D.mark j) = 0) (hd : D.Double p.i) (b : Bool) :
    0 ≤ changedSlot v p.i b x s := by
  have hc (a : Reimbursement (Z p.i) (N p.i)) : x (D.mark p.i) = 0 → 0 ≤ a.cost b x s := by
    intro ha
    have lo := ((Z p.i).number_double).mpr hd
    cases a with
    | zero t => have he := t.layout; omega
    | single t amount => have he := t.layout; omega
    | plain _ => exact le_rfl
    | child t =>
      have e : Ckey ((Z p.i).item x s).key → x (D.value p.i b) = 0 := by
        cases eq : Z p.i with
        | empty no => exact (no (D.double_repr _ hd)).elim
        | single q => exact (q.single hd).elim
        | double q => exact fun h => p.grandchild q hh x s act h ha b
      have pay := t.costRange x s
      have save := t.savingRange x s
      by_cases he : x (D.value p.i b) = 0
      · by_cases hb : s p.i = b <;>
          simp [Reimbursement.cost,Reimbursement.inc,ChildRebate.shift,he,hb] <;> linarith
      · have hn : ¬ Ckey ((Z p.i).item x s).key := fun k => he (e k)
        simp [Ckey] at hn
        simp [Profile.jointC,Profile.event,ind,hn.1,hn.2] at save
        by_cases hb : s p.i = b <;>
          simp [Reimbursement.cost,Reimbursement.inc,ChildRebate.shift,he,hb] <;> linarith
  unfold changedSlot reimbursed
  by_cases ha : x (D.mark p.i) = 0
  · rw [active_reimbursed v 0 _ _ _ ha]
    linarith only [hc (v p.i) ha,payment_ge Z 0 p.i b x s]
  · rw [inactive_revise _ _ _ ha]
    exact sub_nonneg.mpr (payment_ge _ _ _ _ _ _)

section
variable (Z : D.Family) (v : Reimbursements Z N)


theorem surplus_nonneg (reg : D.Regular) (hh : D.Distinct)
    (i : J) (b : Bool) (x : Mask A) (s : J → Bool) : 0 ≤ excessSlot v i b x s :=
  sub_nonneg.mpr (reimbursed_floor v reg hh i b x s)

theorem shift_floor (act : x (D.mark j) = 0) :
    changedSlot v j b x s = (v j).cost b x s := by
  rw [changedSlot,reimbursed,active_reimbursed v 0 _ _ _ act]
  simp [rawPayment,act]

theorem spread_nonexception (reg : D.Regular) (hh : D.Distinct)
    (small : number (Z i).code < 300)
    (na : ((Z i).item x s).key ≠ 55) (nb : ((Z i).item x s).key ≠ 33)
    (b : Bool) : 0 ≤ changedSlot v i b x s := by
  by_cases ha : x (D.mark i) = 0
  swap
  · rw [changedSlot,reimbursed,inactive_revise _ _ _ ha]
    exact sub_nonneg.mpr (payment_ge _ _ _ _ _ _)
  rw [shift_floor Z v ha]
  cases v i with
  | plain _ => exact le_rfl
  | child a => have h := a.layout; omega
  | zero a =>
    let C := decide (x (D.value i b) = 0)
    have hr := (a.range x s).1.trans (a.pointwise reg hh b C x s).1
    by_cases he : s i = b <;>
      simp [Reimbursement.cost,Reimbursement.inc,ZeroSources.shift,he] <;> exact hr
  | single a amount =>
    let C := decide (x (D.value i b) = 0)
    have hr := (a.need_range C x s).1.trans (a.raise_limits reg hh b C x s).1
    have hC (u) : a.rebateC b u x s = 0 := by
      have hx := a.rangeC x s
      have hy := a.rebateC_limits b u x s
      simp [Profile.event,ind,na] at hx
      linarith only [hx,hy]
    have hB (u) : a.rebateB b u x s = 0 := by
      have hx := a.rangeB x s
      have hy := a.rebateB_limits b u x s
      simp [Profile.event,ind,nb] at hx
      linarith only [hx,hy]
    by_cases he : s i = b <;>
      simp [Reimbursement.cost,Reimbursement.inc,SingleRebate.inc,he,hC,hB,Profile.event,ind,na] <;>
      exact hr

theorem pay_nonexception (reg : D.Regular) (hh : D.Distinct)
    (act : x (D.mark j) = 0) (hd : D.Double j)
    (off : ¬ Ckey ((Z j).item x s).key) : 0 ≤ (v j).payment x s := by
  have h := (v j).relief reg hh x s act
  have high := ((Z j).number_double).mpr hd
  have he : (v j).claim x s = 0 := by
    cases v j with
    | zero a => rfl
    | single a amount => have e := a.layout; omega
    | plain _ => rfl
    | child a =>
      simp [Ckey] at off
      have h := a.savingRange x s
      simp [Profile.jointC,Profile.event,ind,off.1,off.2] at h
      unfold Reimbursement.claim
      linarith only [h]
  simpa [he] using h
structure Support : Prop where
  sources : ∀ (j : J) (t : SingleRebate (Z j)) (amount : t.numbers = N j), v j = .single t amount →
    ∀ (x : Mask A) (s : J → Bool) (i k : J) (b c : Bool),
    x (D.mark j) = 0 → D.ht k < D.ht i →
    D.mark j = D.value i b + D.value k c →
    5/6*(t.excessC x s+t.excessB x s) ≤ excessSlot v i b x s + excessSlot v k c x s
  child : ∀ j (P : D.Doubled j), Z j = .double P →
    ∀ (t : SingleRebate (Z P.i)) (amount : t.numbers = N P.i), v P.i = .single t amount →
    ∀ (x : Mask A) (s : J → Bool) (k : J) (b c : Bool),
    x (D.mark j) = 0 → D.mark j = D.value P.i b+D.value k c → s P.i ≠ b →
    let cov := (v j).payment x s+excessSlot v k c x s
    ((Z P.i).item x s |>.key) = 33 → 5/6*t.rebateB b false x s ≤ cov
  rebate : ∀ j (P : D.Doubled j), Z j = .double P →
    ∀ (t : SingleRebate (Z P.i)) (amount : t.numbers = N P.i), v P.i = .single t amount →
    ∀ (x : Mask A) (s : J → Bool) (k : J) (b c : Bool),
    x (D.mark j) = 0 → D.mark j = D.value P.i b+D.value k c → s P.i ≠ b →
    let cov := (v j).payment x s+excessSlot v k c x s
    ((Z P.i).item x s |>.key) = 55 → 5/6*(t.rebateC b true x s-1) ≤ cov

theorem spread_B (t : SingleRebate (Z i)) {hnm : t.numbers = N i} (hv : v i = .single t hnm)
    (hk : ((Z i).item x s).key = 33)
    (ha : x (D.mark i) = 0) (hb : x (D.value i b) = 1) (hn : s i ≠ b) :
    changedSlot v i b x s = -(5/6)*t.rebateB b false x s := by
  have hm : t.raise b false x s = 0 := by
    unfold SingleRebate.raise extendFee
    have h := t.need_range false x s
    norm_num [Profile.eligible,ind,hk,Signed.Table.identical] at h
    have he : t.need false x s = 0 := by linarith only [h]
    norm_num [he,Profile.eligible,ind,hk,Signed.Table.identical]
  rw [shift_floor Z v ha,hv]
  simp [Reimbursement.cost,Reimbursement.inc,SingleRebate.inc,hb,hn,hm]

theorem spread_C (t : SingleRebate (Z i)) {hnm : t.numbers = N i} (hv : v i = .single t hnm)
    (hk : ((Z i).item x s).key = 55)
    (ha : x (D.mark i) = 0) (hb : x (D.value i b) = 0) (hn : s i ≠ b) :
    changedSlot v i b x s = 5/6*(1-t.rebateC b true x s) := by
  have hm : t.raise b true x s = 0 := by
    unfold SingleRebate.raise extendFee
    have h := t.need_range true x s
    norm_num [Profile.eligible,ind,hk,Signed.Table.identical] at h
    have he : t.need true x s = 0 := by linarith only [h]
    norm_num [he,Profile.eligible,ind,hk,Signed.Table.identical]
  have h₁ := t.rangeB x s
  norm_num [Profile.event,ind,hk] at h₁
  have h₂ : t.rebateB b true x s = 0 := by
    linarith only [h₁,t.rebateB_limits b true x s]
  rw [shift_floor Z v ha,hv]
  simp [Reimbursement.cost,Reimbursement.inc,SingleRebate.inc,hb,hn,hm,h₂,Profile.event,ind,hk]

theorem plain_nonnegative (P : D.Doubled j) (hz : Z j = Profile.double P)
    (big : 200 ≤ number (Z P.i).code) (x : Mask A) (s : J → Bool) :
    0 ≤ (v j).payment x s := by
  have he : number (Z j).code/10%10 = number (Z P.i).code/100 := by
    rw [hz,P.index,Profile.kind_eq]
  have lo := ((Z j).number_double).mpr P.double
  cases v j with
  | zero a => have h := a.layout; omega
  | single a amount => have h := a.layout; omega
  | child a => have h := a.layout; omega
  | plain _ => simp [Reimbursement.payment,Reimbursement.cost,Reimbursement.inc]

theorem plain_spread (hi : 200 ≤ number (Z i).code) (lo : number (Z i).code < 300)
    (x : Mask A) (s : J → Bool) (b : Bool) : 0 ≤ changedSlot v i b x s := by
  by_cases ha : x (D.mark i) = 0
  swap
  · rw [changedSlot,reimbursed,inactive_revise _ _ _ ha]
    exact sub_nonneg.mpr (payment_ge _ _ _ _ _ _)
  rw [shift_floor Z v ha]
  cases v i with
  | zero a => have h := a.layout; omega
  | single a amount => have h := a.layout; omega
  | child a => have h := a.layout; omega
  | plain _ => exact le_rfl


end
variable {Z : D.Family} {v : Reimbursements Z N}

theorem Support.from_parent (h : Support Z v) (reg : D.Regular) (hh : D.Distinct)
    (P : D.Doubled j) (hz : Z j = Profile.double P)
    (act : x (D.mark j) = 0) (eq : D.mark j = D.value P.i b+D.value k c)
    (same : D.preferred x s (D.value P.i b) = D.preferred x s (D.value k c)) :
    0 ≤ (v j).payment x s + changedSlot v P.i b x s + excessSlot v k c x s := by
  have low := surplus_nonneg Z v reg hh k c x s
  by_cases hd : D.Double P.i
  · exact add_nonneg (add_nonneg (plain_nonnegative Z v P hz
        (by have h := ((Z P.i).number_double).mpr hd; omega) x s)
      (no_loss P Z v hh act hd b)) low
  have small : number (Z P.i).code < 300 := lt_of_not_ge (fun e => hd (((Z P.i).number_double).mp e))
  by_cases big : 200 ≤ number (Z P.i).code
  · exact add_nonneg (add_nonneg (plain_nonnegative Z v P hz big x s)
      (plain_spread Z v big small x s b)) low
  obtain ⟨q,hq⟩ : ∃ q : D.SinglePair P.i, Z P.i = Profile.single q := by
    cases eq : Z P.i with
    | empty no => exact (no P.parent_repr).elim
    | double r => exact (hd r.double).elim
    | single q => exact ⟨q,rfl⟩
  obtain ⟨t,amount,hv⟩ : ∃ (t : SingleRebate (Z P.i)) (amount : t.numbers = N P.i), v P.i = .single t amount := by
    have pos : 0 < number (Z P.i).code := by rw [hq]; simp only [Profile.code]; split <;> decide
    cases v P.i with
    | zero a => have h := a.layout; omega
    | single a amount => exact ⟨a,amount,rfl⟩
    | child a => have h := a.layout; omega
    | plain _ => contradiction
  have linkC : Ckey ((Profile.double P).item x s).key ↔ ((Z P.i).item x s).key = 55 := by
    rw [hq]
    exact P.C_equiv x s q hh act
  have linkB : Bkey ((Profile.double P).item x s).key ↔ ((Z P.i).item x s).key = 33 := by
    rw [hq]
    exact P.B_equiv x s q hh act
  by_cases ec : ((Z P.i).item x s).key = 55
  · obtain ⟨hm,hb,hn⟩ := P.paid_C hh act eq same (linkC.mpr ec)
    have h₁ := h.rebate _ P hz t amount hv x s k b c act eq hn ec
    rw [spread_C Z v t hv ec hm hb hn]
    linarith only [h₁]
  by_cases eb : ((Z P.i).item x s).key = 33
  · obtain ⟨hm,hb,hn⟩ := P.paid_B hh act eq same (linkB.mpr eb)
    have h₁ := h.child _ P hz t amount hv x s k b c act eq hn eb
    rw [spread_B Z v t hv eb hm hb hn]
    linarith only [h₁]
  have off : ¬ Ckey ((Z j).item x s).key := by rw [hz,linkC]; exact ec
  exact add_nonneg (add_nonneg (pay_nonexception Z v reg hh act P.double off)
    (spread_nonexception Z v reg hh small ec eb b)) low

theorem Support.pair (h : Support Z v) (reg : D.Regular) (hh : D.Distinct) :
    DonorSupport v := by
  intro x s j i k b c act hk eq same
  split
  next hd =>
    intro _
    obtain ⟨P,hz⟩ : ∃ P : D.Doubled j, Z j = Profile.double P := by
      cases Z j with
      | empty no => exact (no (D.double_repr _ hd)).elim
      | single r => exact (r.single hd).elim
      | double P => exact ⟨P,rfl⟩
    have he := D.inj (D.unique_top (D.repr_top _ _ hk eq) (D.repr_top _ _ P.lt P.left))
    subst i
    exact h.from_parent reg hh P hz act eq same
  next hd =>
    intro hc
    have lo : number (Z j).code < 300 :=
      lt_of_not_ge (fun e => hd (((Z j).number_double).mp e))
    cases hv : v j with
    | zero a =>
      rw [hv] at hc
      exact (lt_irrefl _ hc).elim
    | single t amount => exact h.sources j t amount hv x s i k b c act hk eq
    | child t => have h := t.layout; omega
    | plain _ =>
      rw [hv] at hc
      exact (lt_irrefl _ hc).elim


end Transfer

end Reservations.Selection.System
#print axioms Reservations.Selection.System.Transfer.Support.pair
