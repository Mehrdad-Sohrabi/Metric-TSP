import CloudExteriorSparse
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


namespace Reservations.Exterior.Code
open Finset Trees
open scoped Classical
set_option maxHeartbeats 1850000
set_option maxRecDepth 9100
variable {n : ℕ} {counter : Counter} {X I : Type} [DecidableEq X]

theorem treeMean.agree {E : Event} {f g : Sample n → ℝ} (l : List (Edge n))
    (h : ∀ T, E.Holds T → f T = g T) : treeMean l E f = treeMean l E g := by
  refine sum_congr rfl fun T _ => ?_
  by_cases he : E.Holds T <;> simp [he,h]

theorem treeMean.mul (l : List (Edge n)) (E : Event) (f : Sample n → ℝ) (c : ℝ) :
    c * treeMean l E f = treeMean l E (fun T => c * f T) := by
  simp only [treeMean,mul_sum]
  exact sum_congr rfl fun T _ => by split <;> ring

theorem treeMean.refine {E F : Event} {f g : Sample n → ℝ} (l : List (Edge n))
    (h : ∀ T, F.Holds T → E.Holds T ∧ f T = g T) :
    treeMean l F f = treeMean l E (fun T => if F.Holds T then g T else 0) := by
  refine sum_congr rfl fun T _ => ?_
  by_cases ht : F.Holds T
  · simp only [ht,(h _ ht).1,(h _ ht).2,ite_true]
  simp [ht]

theorem list_mass {L : List I} (b : I → Bool) (c : ℝ) :
    (L.map (fun i => if b i then c else 0)).sum = ((L.filter b).length:ℝ) * c := by
  induction L with
  | nil => simp
  | cons i L ih =>
    cases h : b i <;> simp [h,ih,add_mul,add_comm]

namespace Terms
variable {A : Terms X I} {G : Sample n → Layers.Grid X} {S : List X}
    (spec : Counts counter) (h : A.Models G S) (l : List (Edge n))
    {L : List X} {E : Event} {y : Ceiling} {k : ℕ}

noncomputable def piece (G : Layers.Grid X) (K : List X) (y : Ceiling) (u : X) (b : Bool) :=
  G.rate u b * (max 0 (Layers.cap (limit y) (G.price u b)) -
    G.integral K (some (Layers.cap (limit y) (G.price u b))))

include h spec in
theorem rectangle_eq {after : Continuation X} (sub : L ⊆ S) {u : X} (hu : u ∈ L)
    {i : I} (hi : i ∈ A.states u) (b : Bool)
    (ih : (after (later L u) (A.refine E u i) (true,clamp y (A.price u i b)):ℝ) =
      treeMean l (A.refine E u i) (fun T =>
        (G T).integral (later L u) (limit (true,clamp y (A.price u i b))))) :
    (A.rectangle counter n (l.map code) after (later L u) E y u i b:ℝ) =
      treeMean l E (fun T => if (A.refine E u i).Holds T
        then piece (G T) (later L u) y u b else 0) := by
  simp only [rectangle,Rat.cast_mul,Rat.cast_sub,ih,treeMean.const spec,treeMean.sub,treeMean.mul]
  apply treeMean.refine
  intro T ht
  obtain ⟨he,_,price,rate⟩ := h.valid u (sub hu) E i hi T ht
  refine ⟨he,?_⟩
  simp only [piece,rate,Rat.cast_max,Rat.cast_zero,clamp_eq,price,limit,ite_true]

include h spec in
theorem step_eq {after : Continuation X} (sub : L ⊆ S) {u : X} (hu : u ∈ L)
    (ih : ∀ i ∈ A.states u, ∀ b,
      (after (later L u) (A.refine E u i) (true,clamp y (A.price u i b)):ℝ) =
       treeMean l (A.refine E u i) (fun T =>
        (G T).integral (later L u) (limit (true,clamp y (A.price u i b))))) :
    (A.step counter n (l.map code) after L E y u:ℝ) =
      treeMean l E (fun T => (G T).branch (later L u) (limit y) u) := by
  let val := fun T => ∑ b, piece (G T) (later L u) y u b
  rw [step,treeMean.list l E _ _
      (fun T i => if (A.refine E u i).Holds T then val T else 0) (by
        intro i hi
        rw [Rat.cast_add,rectangle_eq spec h l sub hu hi true (ih _ hi true),
          rectangle_eq spec h l sub hu hi false (ih _ hi false),treeMean.add]
        apply treeMean.agree
        intro T _
        split <;> simp [val,Fintype.sum_bool])]
  apply treeMean.agree
  intro T he
  let mask := fun i => decide ((A.refine E u i).Holds T)
  have eq := list_mass (L:=A.states u) mask (val T)
  simp only [mask,decide_eq_true_eq] at eq
  rw [eq]
  by_cases act : (G T).active u
  · obtain ⟨i,hi⟩ := h.select u (sub hu) E T he act
    rw [hi]
    simp [Layers.Grid.branch,act,val,piece]
  have no : (A.states u).filter mask = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro i hi
    simp only [mask,decide_eq_true_eq]
    exact fun hf => act (h.valid u (sub hu) E i hi T hf).2.1
  rw [no]
  simp [Layers.Grid.branch,act]

include spec h in
theorem run_eq (k : ℕ) (sub : L ⊆ S) (nd : L.Nodup) (ok : Ready G L E y k) :
    (A.run counter n (l.map code) k L E y:ℝ) =
      treeMean l E (fun T => (G T).integral L (limit y)) := by
  induction k generalizing L E y with
  | zero =>
    rw [run,Rat.cast_zero,treeMean]
    symm
    exact sum_eq_zero fun T _ => by
      by_cases he : E.Holds T
      · simp [he,empty_integral _ _ (ok _ he).2]
      simp [he]
  | succ k ih =>
    rw [run,treeMean.list l E L _ (fun T u => (G T).branch (later L u) (limit y) u) (by
      intro u hu
      apply step_eq spec h l sub hu
      intro i hi b
      exact ih (fun _ hv => sub (later_sub L u hv)) (nd.filter _) (h.next sub ok hu hi b))]
    exact treeMean.agree l fun T ht => ((G T).integral_eq L nd
      (fun u hu => h.cover T u (sub hu)) _ (ok T ht).1).symm

end Terms
end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.Terms.run_eq
