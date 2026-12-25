import Reservations.TransferPlan

/-!
# Actual reimbursement inequalities for every donor circuit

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
variable [Fintype J] {Z : D.Family} (w : OwnerPlan Z) (m : MeanBounds w)
  (e : EarlyBounds w) (hh : D.Distinct) (reg : D.Regular)
theorem childP_ne_single {j : J} (P : D.Doubled j) (hz : Z j = .double P) (p : D.Profile P.i)
    (hz' : Z P.i = p) (t : SingleRebate (Profile.double P)) {hnm : t.numbers = w.numbers j} :
    childP w m e hh P hz p hz' ≠ .single t hnm := by
  cases p with
  | single q =>
    by_cases hp : D.pairedChild P.i
    · simp [childP, hp]
    · simp [childP, hp]
  | empty _ => simp [childP]
  | double _ => simp [childP]

/-- A type-one statement of the plan is the one of `typeOneData`. -/
theorem stmtP_single (j : J) (p : D.Profile j) (hz : Z j = p) (t : SingleRebate p) {hnm : t.numbers = w.numbers j}
    (h : stmtP w m e hh j p hz = .single t hnm) :
    ∃ (q : D.SinglePair j) (hq : p = .single q) (hp : ¬ D.pairedChild j),
      HEq t (typeOneData w m j q (hz.trans hq) hp).toSingle := by
  cases p with
  | empty no => simp [stmtP] at h
  | single q =>
    by_cases hp : D.pairedChild j
    · simp [stmtP, hp] at h
    · refine ⟨q, rfl, hp, ?_⟩
      simp only [stmtP, hp, dite_false] at h
      exact heq_of_eq (Reimbursement.single.inj h).symm
  | double P => exact absurd h (childP_ne_single w m e hh P hz (Z P.i) rfl t)

omit [Fintype J] in
private theorem typeOne_cast [Fintype J] {j : J} {p : D.Profile j} (q : D.SinglePair j)
    (hq : p = .single q) (t : SingleRebate p) (d : TypeOneData (Profile.single q))
    (ht : HEq t d.toSingle) : ∃ d' : TypeOneData p, t = d'.toSingle ∧ d'.X₀ = d.X₀ ∧
      d'.X₁ = d.X₁ := by
  subst hq
  exact ⟨d, eq_of_heq ht, rfl, rfl⟩

theorem childP_child {j : J} (P : D.Doubled j) (hz : Z j = .double P) (p : D.Profile P.i)
    (hz' : Z P.i = p) (q : D.SinglePair P.i) (hq : p = .single q) (hp : ¬ D.pairedChild P.i) :
    childP w m e hh P hz p hz' = .child (childData w m e hh P q hz (hz'.trans hq) hp) := by
  subst hq
  simp [childP, hp]


theorem source_lower (l i : J) (b : Bool) (x : Mask A) (s : J → Bool) (g : D.Regular) :
    5/6 * w.src l i b x s ≤ excessSlot (statements w m e hh) i b x s :=
  source_bound Z _ g hh w.floor (statements_negFloor w m e hh) l i b x s

include reg in
theorem paired_lower {j : J} (P : D.Doubled j)
    {x : Mask A} {s : J → Bool} {k : J} {b c : Bool}
    (eq : D.mark j = D.value P.i b + D.value k c) (hn : s P.i ≠ b) :
    5/6 * lowerSel P.i (pairedSrc P (w.src P.i) true)
      (pairedSrc P (w.src P.i) false) x s ≤ excessSlot (statements w m e hh) k c x s := by
  have key : lowerSel P.i (pairedSrc P (w.src P.i) true)
      (pairedSrc P (w.src P.i) false) x s = pairedSrc P (w.src P.i) b x s := by
    unfold lowerSel
    cases hs : s P.i <;> cases b <;> simp_all
  rw [key]
  obtain ⟨h1, h2⟩ := double_paired hh P eq
  unfold pairedSrc
  by_cases hd : b = P.d
  · rw [ite_eq_left hd]
    obtain ⟨rfl, rfl⟩ := h1 hd
    exact source_lower w m e hh P.i _ _ x s reg
  · rw [ite_eq_right hd]
    obtain ⟨rfl, rfl⟩ := h2 hd
    exact source_lower w m e hh P.i _ _ x s reg

theorem child_payment {j : J} (P : D.Doubled j) (q : D.SinglePair P.i)
    (hz : Z j = .double P) (hq : Z P.i = .single q) (hp : ¬D.pairedChild P.i)
    (x : Mask A) (s : J → Bool) :
    (statements w m e hh j).payment x s =
        (Reimbursement.child (n := w.numbers j) (childData w m e hh P q hz hq hp)).payment x s := by
  have key : ∀ (p : D.Profile j) (hzp : Z j = p) (hp' : p = .double P),
      (stmtP w m e hh j p hzp).payment x s =
        (Reimbursement.child (n := w.numbers j)
          (childData w m e hh P q (hzp.trans hp') hq hp)).payment x s := by
    intro p hzp hp'
    subst hp'
    simp only [stmtP,childP_child w m e hh P hzp (Z P.i) rfl q hq hp]
  exact key (Z j) rfl hz
omit [Fintype J] in
private theorem heq_single [Fintype J] {j : J} {p p' : D.Profile j} (hp : p = p')
    {t : SingleRebate p} {t' : SingleRebate p'} (ht : HEq t t') (b C : Bool) (x : Mask A)
    (s : J → Bool) :
    t.rebateB b C x s = t'.rebateB b C x s ∧ t.rebateC b C x s = t'.rebateC b C x s ∧
      (p.item x s).key = (p'.item x s).key := by
  subst hp
  rw [eq_of_heq ht]
  exact ⟨rfl, rfl, rfl⟩

include reg in
theorem supported : Support Z (statements w m e hh) where
  sources := by
    intro l t amount hv x s i k b c act hk eq
    obtain ⟨q, hq, hp, ht⟩ := stmtP_single w m e hh l (Z l) rfl t hv
    obtain ⟨d, rfl, h₀, h₁⟩ := typeOne_cast q hq t _ ht
    obtain ⟨rfl,rfl,rfl,rfl⟩ := single_rep hh q hk eq
    apply sources_of_donors (Z l) d.nn₀ d.nn₁
    · rw [h₀]
      exact source_lower w m e hh l _ _ _ _ reg
    · rw [h₁]
      exact source_lower w m e hh l _ _ _ _ reg
  child := by
    intro j P hz t amount hv x s k b c act eq hn cov key
    obtain ⟨q,hq,hp,ht⟩ := stmtP_single w m e hh P.i (Z P.i) rfl t hv
    obtain ⟨eB, -, eK⟩ := heq_single hq ht b false x s
    unfold cov
    rw [eB, child_payment w m e hh P q hz hq hp]
    exact (childLowerP w m hh P q hq hp).key33_bound (w.numbers j) hh (code_double_one P q hp)
      (typeOneData_free w m P.i q hq hp).1 (typeOneData_free w m P.i q hq hp).2
      (e.early j P q hz hq hp) act (eK ▸ key) (paired_lower w m e hh reg P eq hn)
  rebate := by
    intro j P hz t amount hv x s k b c act eq hn cov key
    obtain ⟨q,hq,hp,ht⟩ := stmtP_single w m e hh P.i (Z P.i) rfl t hv
    obtain ⟨-, eC, eK⟩ := heq_single hq ht b true x s
    unfold cov
    rw [eC, child_payment w m e hh P q hz hq hp]
    exact (childLowerP w m hh P q hq hp).key55_bound (w.numbers j) hh (code_double_one P q hp)
      (typeOneData_free w m P.i q hq hp).1 (typeOneData_free w m P.i q hq hp).2
      (e.early j P q hz hq hp) act (eK ▸ key) (paired_lower w m e hh reg P eq hn)

include reg in
theorem donors : DonorSupport (statements w m e hh) :=
  (supported w m e hh reg).pair reg hh

end Transfer

end Reservations.Selection.System
#print axioms Reservations.Selection.System.Transfer.donors
