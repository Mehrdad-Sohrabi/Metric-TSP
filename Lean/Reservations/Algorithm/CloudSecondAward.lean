import CloudSecondMean
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Elementary event arithmetic for the selective scan. An optional extra
mask equation is retained in a common weight through each estimate. -/
noncomputable section
namespace Reservations.Paper.Fair.Search
open Finset Selection Selection.System TSPGap Parity DirectedLP SignedJoin
set_option maxHeartbeats 1800000
set_option maxRecDepth 9800
set_option linter.unusedSectionVars false


open scoped Classical
namespace Select
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {C : Source D} {μ : Mean J A}


namespace Award

abbrev Event (J A : Type) [AddCommGroup A] [Module F A] :=
  Outcome J A → Prop

def wt (d : Option A) (x : Mask A) : ℝ :=
  match d with
  | none => 1
  | some a => 2 * (1 - miss a x)

def Good (D : System I J A) (d : Option A) : Prop :=
  ∀ a, d = some a → Short D 8 a

def cost (μ : Mean J A) (d : Option A) (E : Event J A) :=
  μ (fun z => wt d z.x * ind (E z))

def dry (D : System I J A) (j : J) (z : Outcome J A) : Prop :=
  z.x (D.mark j) = 0

def wants (D : System I J A) (j : J) (b : Bool) (z : Outcome J A) : Prop :=
  dry D j z ∧ z.s j = b

def fails (C : Source D) (j : J) (b : Bool) (z : Outcome J A) : Prop :=
  D.ExclAt (C.rule z) z.x z.s j b

def lost (C : Source D) (j : J) (b : Bool) (z : Outcome J A) : Prop :=
  dry D j z ∧ fails C j b z

def opp (C : Source D) (j : J) (a : A) (z : Outcome J A) : Prop :=
  C.inSpan z (D.mark j + a) ∧ ¬C.inSpan z (D.mark j)

variable {d : Option A} {E G : Event J A}

theorem wt_nonneg (d : Option A) (x : Mask A) : 0 ≤ wt d x := by
  cases d with
  | none => exact zero_le_one
  | some a => exact mul_nonneg (by norm_num) (sub_nonneg.mpr (miss_bounds a x).2)

theorem Good.knows (h : Good D d) (C : Source D) (k : ℕ) :
    Knows C k 1 (fun z => wt d z.x) := by
  cases d with
  | none => exact (Knows.const C k 1).mono le_rfl (by decide)
  | some a => exact (Knows.miss' C (h a rfl) (by decide)).map (fun s => 2*(1-s))

theorem knows_dry (C : Source D) (k : ℕ) (j : J) : Knows C k 1 (dry D j) :=
  (Knows.mask C (Short.mark D j) (by decide)).map (· = 0)

theorem knows_wants (C : Source D) (k : ℕ) (j : J) (b : Bool) :
    Knows C k 2 (wants D j b) :=
  (knows_dry C k j).pair (Knows.coin C j) (fun P s => P ∧ s = b)

theorem knows_span (C : Source D) {k n : ℕ} {a : A} (hs : Short D n a)
    (hn : n ≤ widthLimit) (hb : D.Below k a) :
    Knows C k 1 (fun z => C.inSpan z a) := by
  have h := (Knows.read C (.span a) (k:=k) ⟨hs.mono hn,hb⟩).map (· = true)
  simpa only [Source.read,decide_eq_true_eq] using h

theorem cost_none (μ : Mean J A) (E : Event J A) :
    cost μ none E = μ (fun z => ind (E z)) := by simp [cost,wt]

theorem cost_ext (μ : Mean J A) (d : Option A) {E G : Event J A}
    (h : ∀ z, E z ↔ G z) : cost μ d E = cost μ d G :=
  congrArg (cost μ d) (funext fun z => propext (h z))

theorem ind_and (P Q : Prop) : ind (P ∧ Q) = ind P * ind Q := by
  by_cases p : P <;> simp [ind,p]

theorem ind_or (P Q : Prop) : ind (P ∨ Q) = ind P + ind Q - ind (P ∧ Q) := by
  by_cases p : P <;> simp [ind,p]

variable (H : FairLaw C μ)
include H

theorem nonneg (d : Option A) (E : Event J A) : 0 ≤ cost μ d E :=
  H.nonneg fun z => mul_nonneg (wt_nonneg d _) (ind_nonneg _)

theorem mono (d : Option A) (h : ∀ z, E z → G z) :
    cost μ d E ≤ cost μ d G :=
  H.mono fun z => mul_le_mul_of_nonneg_left (ind_imp (h z)) (wt_nonneg _ _)

theorem union (d : Option A) (E G : Event J A) :
    cost μ d (fun z => E z ∨ G z) =
      cost μ d E + cost μ d G - cost μ d (fun z => E z ∧ G z) := by
  simp only [cost,ind_or,mul_sub,mul_add,H.sub,H.add]

theorem union_le (d : Option A) (E G : Event J A) :
    cost μ d (fun z => E z ∨ G z) ≤ cost μ d E + cost μ d G := by
  rw [union H]
  exact sub_le_self _ (nonneg H _ _)

theorem sum_bound {ι : Type} (U : Finset ι) (f : ι → Event J A)
    (G : Event J A) (h : ∀ z, ind (E z) ≤ ind (G z) + ∑ i ∈ U, ind (f i z))
    (d : Option A) :
    cost μ d E ≤ cost μ d G + ∑ i ∈ U, cost μ d (f i) := by
  have val : cost μ d E ≤ μ (fun z => wt d z.x * (ind (G z) + ∑ i ∈ U, ind (f i z))) :=
    H.mono fun z => mul_le_mul_of_nonneg_left (h z) (wt_nonneg _ _)
  simp only [mul_add,mul_sum,H.add,H.sum] at val
  exact val

theorem coin {n : ℕ} {j : J} (hd : Good D d) (hE : Knows C (D.ht j) n E)
    (hn : n ≤ 1000) (he : ∀ z, E {z with s := Selection.flip j z.s} ↔ E z)
    (b : Bool) :
    cost μ d (fun z => E z ∧ z.s j = b) = cost μ d E / 2 := by
  have h := H.pair_coin ((hd.knows C (D.ht j)).mul
    (hE.pair (Knows.coin C j) (fun P s => ind (P ∧ s = b))))
    (by unfold lengthLimit; omega)
  have eq (z : Outcome J A) :
      wt d z.x * ind (E z ∧ z.s j = b) +
      wt d z.x * ind (E {z with s := Selection.flip j z.s} ∧ Selection.flip j z.s j = b) =
      wt d z.x * ind (E z) := by
    rw [he]
    simp only [Selection.flip,ite_true]
    cases b <;> cases z.s j <;> simp [ind]
  change 2 * cost μ d (fun z => E z ∧ z.s j = b) =
    μ (fun z => wt d z.x * ind (E z ∧ z.s j = b) +
      wt d z.x * ind (E {z with s := Selection.flip j z.s} ∧ Selection.flip j z.s j = b)) at h
  simp only [eq] at h
  change 2 * cost μ d (fun z => E z ∧ z.s j = b) = cost μ d E at h
  linarith only [h]

end Award

end Select
end Reservations.Paper.Fair.Search

#print axioms Reservations.Paper.Fair.Search.Select.Award.coin
