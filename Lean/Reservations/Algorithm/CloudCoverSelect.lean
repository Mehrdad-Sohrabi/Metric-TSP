import CloudCoverRoute
import Reservations.Purchase

/-! Distinguish the first positively purchased primary in each
direction. Its first occurrence is designated, even if the same
column was purchased twice. -/
namespace Reservations.Paper.DirectedLP
open SmallCut

def active (c : Circuit) (z : List ℚ) (d : ℕ) :=
  (c.1.filter fun p => p.2 == d && !(z.getD p.1 0 == 0)).map Prod.fst

def chosen (c : Circuit) (z : List ℚ) (d : ℕ) := (active c z d).getD 0 0

def assignments (c : Circuit) (z : List ℚ) : List Pair :=
  c.2.map fun d => (d,chosen c z d)

def book (solve : Solver) (q : Query) : List ℚ × List Pair :=
  let z := cover solve q
  (z,assignments (expand q.1).1 z)

noncomputable section
open Finset Matrix Classical Cover Multi Purchase
set_option maxHeartbeats 1600000
set_option maxRecDepth 7800
variable {P I C : Type} {V : P → Type} [Fintype C] [Fintype I] [DecidableEq I]
  [∀ p, DecidableEq (V p)] {m : ℕ} {a : C ≃ Fin m}
  {S : ∀ p, Finset (Test (V p))} {arcs : LocalArcs V C}
  {target : C → Option (Dir I)} {d : Dir I → ℕ} {z : List ℚ}

theorem mem_active (hd : Function.Injective d) (t : Dir I) (k : ℕ) :
    k ∈ active (circuit a d target) z (code d (some t)) ↔
      ∃ i, (a i).val = k ∧ target i = some t ∧ readCopies a z i ≠ 0 := by
  simp [active,circuit,readCopies,(code_inj hd).eq_iff]
  constructor <;> rintro ⟨i,rfl,h,g⟩ <;> exact ⟨i,rfl,h,g⟩

theorem chosen_active (hd : Function.Injective d)
    (hx : readCopies a z ∈ instanceSet S arcs target) (t : Dir I) :
    ∃ i, (a i).val = chosen (circuit a d target) z (code d (some t)) ∧
      target i = some t ∧ readCopies a z i ≠ 0 := by
  have h : (1:ℝ) ≤ ∑ i, (if target i = some t then (1:ℝ) else 0) * readCopies a z i :=
    hx.2 (.inr t)
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero (zero_lt_one.trans_le h).ne'
  have hit : target i = some t := by
    by_contra bad
    simp [bad] at hi
  have hi' : readCopies a z i ≠ 0 := by simpa [hit] using hi
  apply (mem_active hd t _).mp
  have mem := (mem_active (a:=a) (target:=target) (z:=z) hd t _).mpr ⟨i,rfl,hit,hi'⟩
  rw [chosen]
  cases hL : active (circuit a d target) z (code d (some t)) with
  | nil => simp [hL] at mem
  | cons k ks => exact List.mem_cons_self

theorem chosen_units (hd : Function.Injective d)
    (hx : readCopies a z ∈ instanceSet S arcs target) :
    ∃ take : Dir I ↪ Units (readCopies a z), ∀ t, target (take t).1 = some t ∧
      (take t).2.val = 0 ∧
      (a (take t).1).val = chosen (circuit a d target) z (code d (some t)) := by
  choose f hf using chosen_active hd hx
  have positive (t : Dir I) : 0 < mult (readCopies a z (f t)) := by
    rw [mult,ite_eq_right (hf t).2.2]
    split <;> decide
  let g : Dir I → Units (readCopies a z) := fun t => ⟨f t,0,positive t⟩
  have inj : Function.Injective g := by
    intro i j e
    exact Option.some.inj ((hf i).2.1.symm.trans
      ((congrArg (fun a : Units (readCopies a z) => target a.1) e).trans (hf j).2.1))
  exact ⟨⟨g,inj⟩,fun t => ⟨(hf t).2.1,rfl,(hf t).1⟩⟩

theorem assigned (hd : Function.Injective d)
    (hx : readCopies a z ∈ instanceSet S arcs target) :
    ∃ take : Dir I ↪ Units (readCopies a z), (∀ t, target (take t).1 = some t) ∧
      (∀ t, (take t).2.val = 0) ∧
      assignments (circuit a d target) z =
        (univ : Finset (Dir I)).toList.map fun t => (d t+1,(a (take t).1).val) := by
  obtain ⟨take,ht⟩ := chosen_units hd hx
  refine ⟨take,fun t => (ht t).1,fun t => (ht t).2.1,?_⟩
  change ((univ : Finset (Dir I)).toList.map (fun t => code d (some t))).map _ = _
  rw [List.map_map]
  exact List.map_congr_left fun t _ => congrArg (Prod.mk (d t+1)) (ht t).2.2.symm

end
end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.assigned
