import CloudStandaloneGraph
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Rational coefficients for the signed comparison.
Assign each distinct row a single admissible location, so a repeated
ordinary row cannot contribute to two different unmarked coefficients. -/
noncomputable section
namespace Reservations.Selection.System
open Finset TSPGap Parity
open scoped Classical
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

variable {I J A M K : Type} [AddCommGroup A] [Module F A] (D : System I J A)
    [Fintype I] [Fintype J] [Fintype A] [DecidableEq A] {R : Cover.Rows M K A}

theorem split_rational (h : D.Enumerates R) (f : A → ℚ)
    (hn : ∀ a, ¬R.Ordinary a → 0 ≤ f a)
    (hz : ∀ a, ¬R.Ordinary a → (∀ i, R.mark i ≠ a) → f a = 0) :
    ∃ (u : I → ℚ) (r t w : J → ℚ),
      D.UnmarkedSupport (fun i => (u i : ℝ)) ∧ D.Single (fun i => (u i : ℝ)) ∧
      (∀ j, 0 ≤ (w j : ℝ)) ∧ ∀ g : A → ℝ,
      (∑ a ∈ univ.erase 0, (f a : ℝ) * g a) =
        D.evaluation (fun i => (u i : ℝ)) (fun j => (r j : ℝ))
          (fun j => (t j : ℝ)) (fun j => (w j : ℝ)) g := by
  let S := (univ.erase (0:A)).filter (fun a => f a ≠ 0)
  have loc (a : S) := D.locate h (fun x => (f x : ℝ))
    (fun x ho hm => by rw [hz x ho hm,Rat.cast_zero]) a
    (mem_erase.mp (mem_filter.mp a.2).1).1 (by exact_mod_cast (mem_filter.mp a.2).2)
  choose pick hread hvalid using loc
  let W := fun i : Locations I J => ∑ a : S, if pick a = i then f a else 0
  have cast (i : Locations I J) : (W i : ℝ) = Parity.collect pick (fun a : S => (f a : ℝ)) i := by
    simp only [W,Parity.collect,Rat.cast_sum]
    exact sum_congr rfl fun a _ => by split <;> simp
  have hit (i : I) (hi : (W (.inl i) : ℝ) ≠ 0) : ∃ a : S, pick a = .inl i := by
    rw [cast] at hi
    obtain ⟨a,_,ha⟩ := exists_ne_zero_of_sum_ne_zero hi
    exact ⟨a,Classical.byContradiction fun no => ha (ite_eq_right no)⟩
  have read_at (a : S) (i : I) (hi : pick a = .inl i) : D.raw i = (a : A) := by
    have eq := hread a
    rw [hi] at eq
    exact eq
  refine ⟨fun i => W (.inl i),fun j => W (.inr (.inl j)),
    fun j => W (.inr (.inr (.inl j))),fun j => W (.inr (.inr (.inr j))),?_,?_,?_,?_⟩
  · intro i hi
    obtain ⟨a,ha⟩ := hit i hi
    change D.admissible (.inl i)
    rw [←ha]
    exact hvalid a
  · intro i hi k hk eq
    obtain ⟨a,ha⟩ := hit i hi
    obtain ⟨b,hb⟩ := hit k hk
    have same : a = b := Subtype.ext ((read_at a i ha).symm.trans (eq.trans (read_at b k hb)))
    exact Sum.inl.inj (ha.symm.trans ((congrArg pick same).trans hb))
  · intro j
    rw [cast]
    apply sum_nonneg
    intro a _
    split
    next he =>
      have eq : D.mark j = (a : A) := by
        have t := hread a
        rw [he] at t
        exact t
      change (0:ℝ) ≤ (f a : ℝ)
      exact_mod_cast hn a (eq ▸ h.extra j)
    next => exact le_rfl
  intro g
  have eq : (∑ a ∈ univ.erase 0, (f a : ℝ)*g a) = ∑ a : S, (f a : ℝ)*g (D.read (pick a)) := by
    calc
      _ = ∑ a ∈ S, (f a : ℝ)*g a := by
        symm
        apply sum_subset (filter_subset _ _)
        intro a ha hh
        have h0 : f a = 0 := by by_contra h'; exact hh (mem_filter.mpr ⟨ha,h'⟩)
        rw [h0,Rat.cast_zero,zero_mul]
      _ = ∑ a : S, (f a : ℝ)*g a := (Finset.sum_attach S (fun a => (f a : ℝ)*g a)).symm
      _ = _ := sum_congr rfl fun a _ => by rw [hread]
  have hc := collect_sum pick (fun a : S => (f a : ℝ)) (fun i => g (D.read i))
  rw [eq,← hc]
  simp only [Fintype.sum_sum_type,read,Sum.elim_inl,Sum.elim_inr,evaluation,cast,sum_add_distrib]
  ring

end Reservations.Selection.System
#print axioms Reservations.Selection.System.split_rational
