import CloudCoverCanonicalFlood
import CloudCoverCanonicalRecord
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The Boolean test of a fundamental cut can be performed by
deleting one tree edge and exploring from its first endpoint. -/
noncomputable section
namespace Reservations.Paper.DirectedLP.PhysicalData
open Finset TSPGap Cover Cover.CycleTree Purchase
open scoped Classical
set_option maxHeartbeats 1550000
set_option maxRecDepth 8800

variable {n : ℕ} {I K E : Type} {G : Groups n I K}
    {A : Physical G E} {f : Physical.Sides (n := n) (I := I)}

open Relation

def SideStep {V : Type} (t : I → V × V) (i : I) (x y : V) : Prop :=
  ∃ j, j ≠ i ∧ Across (t j) x y

variable {V : Type} {t : I → V × V} {i : I} {c : V → F}

theorem side_constant (cut : ∀ j, diff c (t j) = if j = i then 1 else 0)
    {x y : V} (h : ReflTransGen (SideStep t i) x y) : c x = c y := by
  induction h with
  | refl => exact rfl
  | tail _ e ih =>
    obtain ⟨j,ne,l|l⟩ := e <;>
      have eq := sub_eq_zero.mp ((cut j).trans (ite_eq_right ne)) <;>
      rw [l] at eq
    · exact ih.trans eq
    exact ih.trans eq.symm

theorem side_computation (hc : Connected t)
    (cut : ∀ j, diff c (t j) = if j = i then 1 else 0) (x y : V) :
    let reach := ReflTransGen (SideStep t i) (t i).1
    (reach x ↔ reach y) ↔ c x = c y := by
  intro reach
  let f := fun x => if reach x then (1:F) else 0
  have val (j : I) : diff f (t j) = diff c (t j) := by
    rw [cut]
    by_cases hi : j = i
    · subst j
      have no : ¬ reach (t i).2 := by
        intro h
        have ht : diff c (t i) = 0 := sub_eq_zero.mpr (side_constant cut h)
        rw [cut,ite_eq_left rfl] at ht
        exact one_ne_zero ht
      simp [diff,f,no,show reach (t i).1 from .refl]
    have eq : reach (t j).1 ↔ reach (t j).2 := by
      exact ⟨fun h => h.tail ⟨j,hi,.inl rfl⟩,fun h => h.tail ⟨j,hi,.inr rfl⟩⟩
    rw [ite_eq_right hi]
    simp only [diff,f,eq,sub_self]
  have agree : ∀ j, (f-c) (t j).1 = (f-c) (t j).2 := by
    intro j
    exact sub_eq_sub_iff_sub_eq_sub.mp (val j)
  have h : f x - f y = c x - c y := sub_eq_sub_iff_sub_eq_sub.mp (hc _ agree x y)
  rw [← sub_eq_zero,← h,sub_eq_zero]
  by_cases a : reach x <;> by_cases b : reach y <;> simp [f,a,b]

theorem side_bool [Fintype V] {q : Digraph} {name : V → ℕ}
    (h : Describes q name (SideStep t i)) (hc : Connected t)
    (cut : ∀ j, diff c (t j) = if j = i then 1 else 0) (e : V × V) :
    let L := flood q (name (t i).1)
    (L.contains (name e.1) ^^ L.contains (name e.2)) = true ↔ diff c e = 1 := by
  intro L
  have eq : (L.contains (name e.1) = L.contains (name e.2)) ↔ diff c e = 0 := by
    have hr := side_computation hc cut e.1 e.2
    dsimp only at hr
    rw [diff,sub_eq_zero,← hr]
    exact Bool.eq_iff_iff.trans (iff_congr (List.contains_iff_mem.trans (h.seen _ _))
      (List.contains_iff_mem.trans (h.seen _ _)))
  have hzero : diff c e = 1 ↔ ¬diff c e = 0 := by
    rcases Parity.binary (diff c e) with hz|hz <;> simp [hz]
  rw [hzero,←eq]
  cases L.contains (name e.1) <;> cases L.contains (name e.2) <;> decide

end Reservations.Paper.DirectedLP.PhysicalData
#print axioms Reservations.Paper.DirectedLP.PhysicalData.side_bool
