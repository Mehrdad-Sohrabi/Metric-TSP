import CloudCoverPrinted
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Reading the physical label of a designated primary. The first
copy has occurrence number zero, even if the LP bought two copies. -/
namespace Reservations.Paper.DirectedLP
open Finset TSPGap Cover Laminar Multi Wall Purchase Purchase.Offer Purchase.Offer.Diagram Paths.Graphic
set_option maxHeartbeats 1750000
set_option maxRecDepth 8600

def slotAddress (q : List Pair) (i : ℕ) :=
  ((q.filter fun e => e.1 == i).getD 0 (0,0)).2

def slotEdge (q : List Receipt) (i : ℕ) :=
  ((q.filter fun e => e.1 == (i,0)).getD 0 ((0,0),0,0)).2.1

def primaryLabel (q : Display) (i : ℕ) := slotEdge q.2 (slotAddress q.1 i)

noncomputable section
open scoped Classical
variable {n : ℕ} {I C P : Type} [Fintype I] [Fintype C] [DecidableEq I]
    {F : Offer n I P C} {Z : C → ℝ} {c : Edge n → ℝ}
    {take : Dir I ↪ Units Z} {M : Packets c Z take (costs F c)}
    {xs : List ℚ} {a : C ≃ Fin xs.length}
    {d : Dir I → ℕ} {o : Display}

theorem first_mem {α : Type} {X : List α} {x : α} (z : α) (h : x ∈ X) :
    X.getD 0 z ∈ X := by
  cases X
  · contradiction
  simp

theorem units_ext {u v : Units Z} (h : u.1 = v.1) (k : u.2.val = v.2.val) : u = v := by
  obtain ⟨i,a⟩ := u
  obtain ⟨j,b⟩ := v
  dsimp only at h k
  subst j
  rw [Fin.ext k]

theorem primaryLabel_spec (inj : Function.Injective d)
    (first : ∀ t, (take t).2.val = 0)
    (mark : o.1.Perm ((univ : Finset (Dir I)).toList.map (fun t => (d t+1,(a (take t).1).val))))
    (hit : ∀ b, b ∈ o.2 ↔ ∃ k : Units Z, issuedRow a Scan.number M k = b) (i : Dir I) :
    primaryLabel o (d i+1) = Scan.number (M.main i) + 1 := by
  have addr : slotAddress o.1 (d i+1) = (a (take i).1).val := by
    have h : (d i+1,(a (take i).1).val) ∈ o.1.filter (fun e => e.1 == d i+1) :=
      List.mem_filter.mpr ⟨mark.mem_iff.mpr
        (List.mem_map.mpr ⟨i,by simp,rfl⟩),by simp⟩
    obtain ⟨mem,eq⟩ := List.mem_filter.mp (first_mem (0,0) h)
    obtain ⟨j,_,hj⟩ := List.mem_map.mp (mark.mem_iff.mp mem)
    rw [←hj] at eq
    have e : j = i := inj (Nat.add_right_cancel (beq_iff_eq.mp eq))
    subst j
    exact (congrArg Prod.snd hj).symm
  rw [primaryLabel,addr]
  have h : issuedRow a Scan.number M (take i) ∈ o.2.filter
      (fun e => e.1 == ((a (take i).1).val,0)) :=
    List.mem_filter.mpr ⟨(hit _).mpr ⟨_,rfl⟩,by simp [issuedRow,first]⟩
  obtain ⟨mem,eq⟩ := List.mem_filter.mp (first_mem ((0,0),0,0) h)
  obtain ⟨k,hk⟩ := (hit _).mp mem
  rw [←hk] at eq
  have k_eq : k = take i := by
    have hp : (a k.1).val = (a (take i).1).val ∧ k.2.val = 0 := by simpa [issuedRow] using eq
    exact units_ext (a.injective (Fin.ext hp.1)) (hp.2.trans (first i).symm)
  subst k
  unfold slotEdge
  rw [←hk]
  simp [issuedRow,M.kept,code]

end
end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.primaryLabel_spec
