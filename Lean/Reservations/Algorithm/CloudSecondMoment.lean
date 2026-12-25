import CloudSecondFresh
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Weighted empirical averages. A rescaling of the total and of all binary
columns preserves every bounded function of the corresponding observations. -/
noncomputable section
namespace Reservations.Paper.Fair.Search
open Finset Selection Selection.System TSPGap Parity DirectedLP SignedJoin
set_option maxHeartbeats 1800000
set_option maxRecDepth 9500
set_option linter.unusedSectionVars false

open scoped Classical
namespace Select

abbrev Pool := List SeedMass

def total (L : Pool) (f : Seed → ℝ) := (L.map fun t => (t.2:ℝ) * f t.1).sum
def mean (L : Pool) (f : Seed → ℝ) := total L f / mass L

theorem total_const (L : Pool) (c : ℝ) : total L (fun _ => c) = mass L * c := by
  induction L with
  | nil => simp [total,mass]
  | cons a L ih =>
    simp only [total,mass,List.map_cons,List.sum_cons,add_mul] at ih ⊢
    rw [ih]

theorem total_add (L : Pool) (f g : Seed → ℝ) :
    total L (fun x => f x + g x) = total L f + total L g := by
  induction L with
  | nil => simp [total]
  | cons a L ih =>
    simp only [total,List.map_cons,List.sum_cons,mul_add] at ih ⊢
    rw [ih]
    ring

theorem total_mul (L : Pool) (a : ℝ) (f : Seed → ℝ) :
    total L (fun x => a*f x) = a*total L f := by
  induction L with
  | nil => simp [total]
  | cons t L ih =>
    simp only [total,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    ring

theorem total_gate (L : Pool) {t : Seed → ℕ → Bool} {i : ℕ} :
    total L (fun x => if t x i then 1 else 0) = moment t i L := by
  simp [total,moment,mul_ite]

theorem mean_const {L : Pool} (hL : 0 < mass L) (c : ℝ) :
    mean L (fun _ => c) = c := by
  rw [mean,total_const]
  field_simp

theorem mean_add (L : Pool) (f g : Seed → ℝ) :
    mean L (fun x => f x + g x) = mean L f + mean L g := by
  rw [mean,total_add,add_div]; rfl

theorem mean_mul (L : Pool) (a : ℝ) (f : Seed → ℝ) :
    mean L (fun x => a*f x) = a*mean L f := by
  rw [mean,total_mul,mul_div_assoc]; rfl

theorem total_mono (L : Pool) {f g : Seed → ℝ} (h : ∀ x ∈ L, f x.1 ≤ g x.1) :
    total L f ≤ total L g := by
  induction L with
  | nil => exact le_rfl
  | cons t L ih =>
    simp only [total,List.map_cons,List.sum_cons] at ih ⊢
    exact add_le_add (mul_le_mul_of_nonneg_left (h t List.mem_cons_self) (by positivity))
      (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

theorem mean_mono {L : Pool} (hL : 0 < mass L) {f g : Seed → ℝ}
    (h : ∀ x, f x ≤ g x) : mean L f ≤ mean L g :=
  div_le_div_of_nonneg_right (total_mono _ (fun _ _ => h _)) hL.le

theorem mean_witness {L : Pool} (hL : 0 < mass L) (f : Seed → ℝ) :
    ∃ x ∈ L, mean L f ≤ f x.1 := by
  have hn : L.toFinset.Nonempty := by
    cases L with
    | nil => simp [mass] at hL
    | cons a L => exact ⟨a,by simp⟩
  obtain ⟨x,hx,hm⟩ := exists_max_image L.toFinset (fun x => f x.1) hn
  refine ⟨x,List.mem_toFinset.mp hx,?_⟩
  conv_rhs => rw [← mean_const hL (f x.1)]
  exact div_le_div_of_nonneg_right
    (total_mono _ (fun t ht => hm t (List.mem_toFinset.mpr ht))) hL.le

def shares (L R : Pool) (t : Seed → Bool) :=
  mean L (fun s => if t s then 1 else 0) = mean R (fun s => if t s then 1 else 0)

variable {β : Type} {read : Seed → β → Bool} {L R : Pool}
def matchesAll (read : Seed → β → Bool) (q : List (β × Bool)) (x : Seed) :=
  q.all fun t => read x t.1 == t.2

theorem share_functions {n : ℕ}
    {ok : β → Prop} (h : ∀ q : List (β × Bool), q.length ≤ n →
      (∀ t ∈ q, ok t.1) → shares L R (matchesAll read q))
    (f : Seed → ℝ) (U : List β) (hu : U.length ≤ n) (ho : ∀ t ∈ U, ok t)
    (hf : ∀ x y, (∀ t ∈ U, read x t = read y t) → f x = f y) :
    mean L f = mean R f := by
  suffices main : ∀ (V : List β) (Q : List (β × Bool)), V.length + Q.length ≤ n →
      (∀ t ∈ V, ok t) → (∀ t ∈ Q, ok t.1) →
      (∀ x y, matchesAll read Q x = true → matchesAll read Q y = true →
        (∀ t ∈ V, read x t = read y t) → f x = f y) →
      mean L (fun x => if matchesAll read Q x then f x else 0) =
        mean R (fun x => if matchesAll read Q x then f x else 0) by
    simpa [matchesAll] using main U [] (by simpa using hu) ho (by simp) (fun x y _ _ => hf x y)
  intro V
  induction V with
  | nil =>
    intro Q hn _ hq he
    have eq : ∃ c : ℝ, ∀ x, matchesAll read Q x = true → f x = c := by
      by_cases yes : ∃ x, matchesAll read Q x = true
      · obtain ⟨y,hy⟩ := yes
        exact ⟨f y,fun x hx => he x y hx hy (by simp)⟩
      exact ⟨0,fun x hx => (yes ⟨x,hx⟩).elim⟩
    obtain ⟨c,hc⟩ := eq
    have rep : (fun x => if matchesAll read Q x then f x else 0) =
        fun x => c*(if matchesAll read Q x then 1 else 0) := by
      funext x
      by_cases hx : matchesAll read Q x = true
      · simp only [hx,hc x hx,ite_true,mul_one]
      simp [hx]
    rw [rep,mean_mul,mean_mul]
    exact congrArg (c*·) (h Q (by simpa using hn) hq)
  | cons a V ih =>
    intro Q hn hv hq he
    let branch := fun b x => if matchesAll read ((a,b)::Q) x then f x else 0
    have yes (b : Bool) : mean L (branch b) = mean R (branch b) := by
      apply ih ((a,b)::Q) (by simp at hn ⊢;omega)
        (fun t ht => hv _ (List.mem_cons_of_mem _ ht))
      · intro t ht
        rcases List.mem_cons.mp ht with rfl|ht
        · exact hv _ List.mem_cons_self
        exact hq _ ht
      intro x y hx hy hw
      simp only [matchesAll,List.all_cons,Bool.and_eq_true,beq_iff_eq] at hx hy
      apply he x y hx.2 hy.2
      intro t ht
      rcases List.mem_cons.mp ht with rfl|ht
      · exact hx.1.trans hy.1.symm
      exact hw _ ht
    have split : (fun x => if matchesAll read Q x then f x else 0) =
        fun x => branch false x + branch true x := by
      funext x
      cases h : read x a <;> simp [branch,matchesAll,h]
    rw [split,mean_add,mean_add,yes,yes]

end Select
end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.Select.share_functions
