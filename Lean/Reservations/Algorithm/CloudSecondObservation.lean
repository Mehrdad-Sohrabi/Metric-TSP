import CloudCoverCompression
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Observation vocabulary for the selective pass. Its two constant bounds
are independent of the size of the book. Only pin-span observations are
restricted by the observation time. -/
noncomputable section
namespace Reservations.Paper.Fair.Search
open Finset Selection Selection.System TSPGap Parity DirectedLP SignedJoin
set_option maxHeartbeats 1800000
set_option maxRecDepth 9500
set_option linter.unusedSectionVars false

open scoped Classical
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}

namespace Select

def widthLimit : ℕ := 256
def lengthLimit : ℕ := 16384

def Short (D : System I J A) (n : ℕ) (a : A) :=
  ∃ xs : List I, xs.length ≤ n ∧ (xs.map D.raw).sum = a

namespace Short
variable {k l : ℕ} {a b : A}

theorem zero (D : System I J A) : Short D 0 0 := ⟨[],by simp,by simp⟩
theorem raw (D : System I J A) (i : I) : Short D 1 (D.raw i) :=
  ⟨[i],by simp,by simp⟩
theorem value (D : System I J A) (i : J) (d : Bool) : Short D 1 (D.value i d) :=
  raw D _
theorem add (ha : Short D k a) (hb : Short D l b) : Short D (k+l) (a+b) := by
  obtain ⟨u,hu,rfl⟩ := ha
  obtain ⟨v,hv,rfl⟩ := hb
  exact ⟨u ++ v,by simp;omega,by simp⟩
theorem mark (D : System I J A) (j : J) : Short D 2 (D.mark j) :=
  (raw D (D.p j)).add (raw D (D.v j))
theorem mono (ha : Short D k a) (hl : k ≤ l) : Short D l a :=
  let ⟨u,hu,he⟩ := ha; ⟨u,hu.trans hl,he⟩

theorem below (ha : Short D k a) (hb : ∀ i,D.Below D.n (D.raw i)) : D.Below D.n a := by
  obtain ⟨u,hu,rfl⟩ := ha
  clear hu
  induction u with
  | nil => simp [Below]
  | cons i u ih =>
    rw [List.map_cons,List.sum_cons]
    exact below_sum (hb _) ih

end Short

structure Outcome (J A : Type) [AddCommGroup A] [Module F A] where
  x : Mask A
  s : J → Bool
  ω : TrialWords J

inductive Test (J A : Type)
  | mask (a : A)
  | span (a : A)
  | bit (j : J)
  | extra (j : J) (b : Bool)

variable [Fintype J]

structure Source (D : System I J A) where
  hh : D.Distinct
  δ : D.Descending

namespace Source
variable (C : Source D)

def rule (w : Outcome J A) := D.paperRule (C.δ.tests C.hh w.ω)

def inSpan (w : Outcome J A) (a : A) : Prop :=
  D.FallsR (C.rule w) w.x w.s a

def read (w : Outcome J A) : Test J A → Bool
  | .mask a => decide (w.x a = 1)
  | .span a => decide (C.inSpan w a)
  | .bit j => w.s j
  | .extra j b => decide (TrialWords.includeExtra w.ω j b)

theorem rule_eq {u v : Outcome J A} {j : J} (b : Bool)
    (h : TrialWords.includeExtra u.ω j b ↔ TrialWords.includeExtra v.ω j b)
    (P : Finset I) :
    C.rule u j b P ↔ C.rule v j b P := by
  have hw : (C.δ.tests C.hh u.ω).wit j b = (C.δ.tests C.hh v.ω).wit j b := by
    simp only [Descending.tests]
    split
    · next hd =>
        cases hx : (D.doubled C.hh hd).some.supplement (D.forcedW (C.δ.red j b) j) with
        | none => simp only [Doubled.witnesses,hx]
        | some z =>
          cases z
          simp only [Doubled.witnesses,hx,h]
    rfl
  unfold rule paperRule
  rw [hw]
  rfl

theorem span_eq {u v : Outcome J A} {k : ℕ} {a : A}
    (hk : k ≤ D.n) (ha : D.Below k a)
    (hx : ∀ j, D.ht j < k → u.x (D.mark j) = v.x (D.mark j))
    (hs : ∀ j, D.ht j < k → u.s j = v.s j)
    (hw : ∀ j, D.ht j < k → ∀ b, TrialWords.includeExtra u.ω j b ↔ TrialWords.includeExtra v.ω j b) :
    C.inSpan u a ↔ C.inSpan v a := by
  unfold inSpan FallsR
  rw [D.stableR _ _ _ ha hk,D.stableR _ _ _ ha hk,LR,LR,D.agreeR _ _ _ _ hx hs]
  rw [D.runR_rule_agreeP (C.rule u) (C.rule v) v.x v.s k
    (fun j hj b P => C.rule_eq _ (hw j hj b) P)]

end Source

def Valid (D : System I J A) (k : ℕ) : Test J A → Prop
  | .mask a => Short D widthLimit a
  | .span a => Short D widthLimit a ∧ D.Below k a
  | .bit _ => True
  | .extra _ _ => True

def Knows {α : Type} (C : Source D) (k n : ℕ) (f : Outcome J A → α) :=
  ∃ L : List (Test J A), L.length ≤ n ∧ (∀ t ∈ L, Valid D k t) ∧
    ∀ x y : Outcome J A, (∀ t ∈ L, C.read x t = C.read y t) → f x = f y

namespace Knows
variable {C : Source D} {k n m : ℕ} {α β γ : Type}
    {f : Outcome J A → α} {g : Outcome J A → β}

theorem const (C : Source D) (k : ℕ) (z : α) : Knows C k 0 (fun _ => z) :=
  ⟨[],by simp,by simp,by simp⟩

theorem read (C : Source D) (t : Test J A) (ht : Valid D k t) :
    Knows C k 1 (fun x => C.read x t) :=
  ⟨[t],by simp,by simpa using ht,fun _ _ h => h _ (List.mem_singleton_self _)⟩

theorem map (hf : Knows C k n f) (q : α → β) : Knows C k n (fun x => q (f x)) := by
  obtain ⟨L,hl,hv,h⟩ := hf
  exact ⟨L,hl,hv,fun x y he => congrArg q (h x y he)⟩

theorem pair (hf : Knows C k n f) (hg : Knows C k m g) (q : α → β → γ) :
    Knows C k (n+m) (fun x => q (f x) (g x)) := by
  obtain ⟨L,hl,hv,h⟩ := hf
  obtain ⟨R,hr,hw,h'⟩ := hg
  refine ⟨L ++ R,by simp;omega,?_,fun x y he => ?_⟩
  · intro t ht
    exact (List.mem_append.mp ht).elim (hv _) (hw _)
  exact congrArg₂ q (h x y (fun t ht => he _ (List.mem_append_left _ ht)))
    (h' x y (fun t ht => he _ (List.mem_append_right _ ht)))

theorem mono (hf : Knows C k n f) {l : ℕ} (hk : k ≤ l) (hn : n ≤ m) : Knows C l m f := by
  obtain ⟨L,hl,hv,h⟩ := hf
  refine ⟨L,hl.trans hn,?_,h⟩
  intro t ht
  specialize hv t ht
  cases t with
  | span a => exact ⟨hv.1,fun u hu => hv.2 _ (hk.trans hu)⟩
  | _ => exact hv

end Knows
end Select
end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.Select.Source.span_eq

