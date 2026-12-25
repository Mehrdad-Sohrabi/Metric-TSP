import CloudCoverCanonicalSize
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Direct each group by increasing identifier. The two issued
records give the same displayed list after this reorientation. -/
noncomputable section
namespace Reservations.Paper.DirectedLP.PhysicalData
open Finset TSPGap Cover Cover.CycleTree Purchase
open scoped Classical
set_option maxHeartbeats 1550000
set_option maxRecDepth 8800

variable {n : ℕ} {I K E : Type} {G : Groups n I K}
    {A : Physical G E} {f : Physical.Sides (n := n) (I := I)}

variable {m : ℕ} {H : Groups n (Fin m) K} {u : Grouped}
    {d : Dir (Fin m) → ℕ}

def swapDir (b : I → Bool) : Equiv.Perm (Dir I) where
  toFun i := (i.1, i.2 ^^ b i.1)
  invFun i := (i.1, i.2 ^^ b i.1)
  left_inv := by rintro ⟨i,x⟩; cases x <;> cases eq : b i <;> simp [eq]
  right_inv := by rintro ⟨i,x⟩; cases x <;> cases eq : b i <;> simp [eq]

def increasing (d : Dir (Fin m) → ℕ) (i : Fin m) := decide (d (i,true) < d (i,false))

theorem sorted (hd : Function.Injective d) (i : Fin m) :
    let d' := d ∘ swapDir (increasing d)
    d' (i,false) < d' (i,true) := by
  have ne : d (i,true) ≠ d (i,false) := fun e => by
    have q := hd e
    simp at q
  by_cases h : d (i,true) < d (i,false)
  · simpa [increasing,swapDir,h] using h
  simpa [increasing,swapDir,h] using lt_of_le_of_ne (le_of_not_gt h) (Ne.symm ne)

theorem read_swapped (H : Groups n (Fin m) K) (d : Dir (Fin m) → ℕ) (b : Fin m → Bool) :
    readRow (turn H b) (d ∘ swapDir b) = readRow H d ∘ swapDir b := by
  funext i
  rcases i with ⟨i,x⟩
  cases x <;> cases eq : b i <;> simp [readRow,turn,swapDir,selectedEdge,eq]

theorem swapped (b : Fin m → Bool) (p : Lists u.1 (readRow H d)) :
    Lists u.1 (readRow (turn H b) (d ∘ swapDir b)) := by
  rw [read_swapped]
  have h : Lists (univ : Finset (Dir (Fin m))).toList (swapDir b) := by
    apply lists_of_nodup (nodup_toList _) (swapDir b).injective
    exact fun i => iff_of_true (by simp) ((swapDir b).surjective i)
  exact p.trans (h.map (readRow H d))

end Reservations.Paper.DirectedLP.PhysicalData
#print axioms Reservations.Paper.DirectedLP.PhysicalData.swapped
