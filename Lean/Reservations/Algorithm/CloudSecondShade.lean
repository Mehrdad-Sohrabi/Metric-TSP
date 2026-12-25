import CloudSecondEarly
import CloudAwardBase
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


noncomputable section
namespace Reservations.Paper.Fair.Search
open Finset Selection Selection.System TSPGap Parity DirectedLP SignedJoin
set_option maxHeartbeats 1800000
set_option maxRecDepth 9500
set_option linter.unusedSectionVars false

open scoped Classical
namespace Select
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {C : Source D}


variable {μ : Mean J A}

def Shade (D : System I J A) (n : ℕ) (f : Mask A → ℝ) : Prop :=
  f = (fun _ => 1) ∨ ∃ d, Short D n d ∧ f = fun x => 2 * (1 - miss d x)


variable {i j k l : J} {a d : A} {n m : ℕ} {f : Mask A → ℝ}

theorem Shade.nn (q : Shade D n f) (x : Mask A) : 0 ≤ f x := by
  rcases q with rfl | ⟨d,_,rfl⟩
  · norm_num
  exact mul_nonneg (by norm_num) (sub_nonneg.mpr (miss_bounds _ _).2)

theorem Shade.knows (q : Shade D n f) (hn : n ≤ widthLimit) (C : Source D) (k : ℕ) :
    Knows C k 1 (fun z => f z.x) := by
  rcases q with rfl | ⟨d,hd,rfl⟩
  · exact (Knows.const C k 1).mono le_rfl (by decide)
  exact (Knows.miss' C hd hn).map (fun v => 2 * (1 - v))

theorem Shade.trim (q : Shade D n f) (ht : D.Top m (D.mark i)) :
    ∃ g, Shade D (n+2) g ∧ (∀ x, g (x + D.test m) = g x) ∧
      ∀ x, f x * miss (D.mark i) x = g x * miss (D.mark i) x := by
  rcases q with rfl | ⟨d,hd,rfl⟩
  · exact ⟨_,.inl rfl,fun _ => rfl,fun _ => rfl⟩
  rcases binary (D.test m d) with h|h
  · exact ⟨_,.inr ⟨d,hd.mono (by omega),rfl⟩,by simp [miss,LinearMap.add_apply,h],fun _ => rfl⟩
  refine ⟨_,.inr ⟨d+D.mark i,hd.add (Short.mark D i),rfl⟩,?_,?_⟩
  · intro x; simp only [miss,LinearMap.add_apply,map_add,h,ht.2];rw [add_add_add_comm,double_zero,add_zero]
  intro x
  by_cases hx : x (D.mark i) = 0 <;> simp [miss,ind,hx]

theorem Shade.two (q : Shade D n f) (hn : n ≤ widthLimit)
    (H : FairLaw C μ) (g : D.Regular) (hb : ∀ i,D.Below D.n (D.raw i)) (h : i ≠ j) :
    μ (fun z => f z.x * miss (D.mark i) z.x * miss (D.mark j) z.x) ≤ 1/4 := by
  have km (i : J) := Knows.miss' (k:=0) C (Short.mark D i) (by decide)
  rw [H.mask_eq (f:=fun x => f x * miss (D.mark i) x * miss (D.mark j) x) g hb (((q.knows hn C 0).mul (km i)).mul (km j)) (by decide)]
  have e := D.fair_two C.hh g.complete h
  rcases q with rfl|⟨d,hd,rfl⟩
  · simpa only [one_mul] using e.le
  have hal := D.E_halving_two g.complete (D.mark_below i) (D.mark_below j) (hd.below hb)
  have ea (x : Mask A) : 2 * (1 - miss d x) * miss (D.mark i) x * miss (D.mark j) x =
      2 * (miss (D.mark i) x * miss (D.mark j) x) -
      2 * (miss (D.mark i) x * miss (D.mark j) x * miss d x) := by ring
  simp only [ea,D.E_sub,D.E_mul]
  linarith only [e,hal]

theorem Shade.three (q : Shade D n f) (hn : n ≤ widthLimit)
    (H : FairLaw C μ) (g : D.Regular) (hb : ∀ i,D.Below D.n (D.raw i))
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hne : D.mark k ≠ D.mark i + D.mark j) :
    μ (fun z => f z.x * miss (D.mark i) z.x * miss (D.mark j) z.x * miss (D.mark k) z.x) ≤ 1/8 := by
  have km (i : J) := Knows.miss' (k:=0) C (Short.mark D i) (by decide)
  rw [H.mask_eq (f:=fun x => f x * miss (D.mark i) x * miss (D.mark j) x * miss (D.mark k) x) g hb ((((q.knows hn C 0).mul (km i)).mul (km j)).mul (km k)) (by decide)]
  have e := D.fair_three C.hh g.complete hij hik hjk hne
  rcases q with rfl|⟨d,hd,rfl⟩
  · simpa only [one_mul] using e.le
  have hal := D.E_halving_three g.complete (D.mark_below i) (D.mark_below j)
    (D.mark_below k) (hd.below hb)
  have ea (x : Mask A) :
      2 * (1 - miss d x) * miss (D.mark i) x * miss (D.mark j) x * miss (D.mark k) x =
      2 * (miss (D.mark i) x * miss (D.mark j) x * miss (D.mark k) x) -
      2 * (miss (D.mark i) x * miss (D.mark j) x * miss (D.mark k) x * miss d x) := by ring
  simp only [ea,D.E_sub,D.E_mul]
  linarith only [e,hal]

end Select
end Reservations.Paper.Fair.Search

#print axioms Reservations.Paper.Fair.Search.Select.Shade.two
#print axioms Reservations.Paper.Fair.Search.Select.Shade.three

