import Reservations.ChainLocal
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Present masses, read from above

The present mass at a cell `D` is the mass of the paid directions whose chain ends at `D`, landing
in `D`. By `starOf_eq_iff_above` the directions ending at `D` are read from the retention seen from
`D` (`aboveKeep`), so the present mass is a function of the retention of the strict supersets of
`D` only (`presentMass_congr`): retention rules stated with present masses are local rules of the
downward process (`RetRule.local_presentMass`).

* `presentMass`: the present mass at `D` read from above, for any portion function;
* `chain_present`: under a retention keeping `D`, the chain pool's volumes in the directions with
  `A* = D` add up to the present mass at `D`;
* `procChain_present`: the same at a special wall of the process, for the chain pool of the common
  portions.
-/
noncomputable section
namespace Reservations.Laminar
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open scoped Classical
set_option maxHeartbeats 4000000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}

section Present
variable (hn : 0 < n) (C : ChildTrees d)
  (por : Fin (Fintype.card C.Edge + (zeroEdges c T).card) → Label n → ℝ) (root : Fin n)

/-- The adjacency of paid link `j`. -/
abbrev paidAdj (j : Fin (Fintype.card C.Edge)) : Adjacency d :=
  C.adj ((Fintype.equivFin C.Edge).symm j).1 ((Fintype.equivFin C.Edge).symm j).2

/-- The weights of paid link `j`: its portions, cleared at the root. -/
abbrev paidWeights (j : Fin (Fintype.card C.Edge)) : Label n → ℝ :=
  clearAt (paidAdj C j) root (por (Fin.castAdd _ j))

/-- **The present mass at `D`, read from above**: the mass landing in `D` of the paid directions
whose chain, for the retention seen from `D`, ends at `D`. -/
def presentMass (K : Finset (Fin n) → Prop) (D : Finset (Fin n)) : ℝ :=
  ∑ j : Fin (Fintype.card C.Edge), ∑ b : Bool,
    if (starOf hn (keep := aboveKeep K D) (paidAdj C j) (paidWeights C por root j) root b).val = D
    then massIn (paidAdj C j) (paidWeights C por root j) root b D else 0

/-- The present mass at `D` reads the retention only on the strict supersets of `D`. -/
theorem presentMass_congr {K K' : Finset (Fin n) → Prop} {D : Finset (Fin n)}
    (h : ∀ E, D ⊂ E → (K E ↔ K' E)) :
    presentMass hn C por root K D = presentMass hn C por root K' D := by
  unfold presentMass
  rw [aboveKeep_congr h]

/-- **Rules stated with present masses are local.** -/
theorem RetRule.local_presentMass (Φ : Finset (Fin n) → ℝ → Prop) :
    RetRule.Local (fun K D => Φ D (presentMass hn C por root K D)) := by
  intro K K' D h
  simp only [presentMass_congr hn C por root h]

theorem paidWeights_nonneg (pnn : ∀ i e, 0 ≤ por i e) (j : Fin (Fintype.card C.Edge))
    (e : Label n) : 0 ≤ paidWeights C por root j e := by
  unfold paidWeights clearAt
  split
  · exact le_rfl
  · exact pnn _ e

theorem presentMass_nonneg (pnn : ∀ i e, 0 ≤ por i e) (K : Finset (Fin n) → Prop)
    (D : Finset (Fin n)) : 0 ≤ presentMass hn C por root K D :=
  sum_nonneg fun j _ => sum_nonneg fun b _ => by
    split
    · exact massIn_nonneg _ (paidWeights_nonneg C por root pnn j) root b D
    · exact le_rfl

variable {hx : x ∈ subtourLP n} (L : d.Schedules hx) (hc : IsMetric c)
  {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)

/-- **The chain pool carries the present masses.** Under a retention keeping a nonempty cell `D`,
the chain pool's volumes in the paid directions with `A* = D` add up to the present mass at `D`
read from above. -/
theorem chain_present {keep : Finset (Fin n) → Prop} {htop : keep univ} {hsingle : ∀ v, keep {v}}
    (hT : IsKruskal (-c) T) (pnn pone pused hlow) {D : Finset (Fin n)} (hD : D.Nonempty)
    (hKD : keep D) :
    ∑ j : Fin (Fintype.card C.Edge), ∑ b : Bool,
      (if (starOf hn (keep := keep) (paidAdj C j) (paidWeights C por root j) root b).val = D
        then volume ((chainPool hn (keep := keep) (htop := htop) (hsingle := hsingle) C por L hc hK
          hT root pnn pone pused hlow).a (Fin.castAdd _ j,b)) else 0) =
      presentMass hn C por root keep D := by
  unfold presentMass
  refine sum_congr rfl fun j _ => sum_congr rfl fun b _ => ?_
  have hiff := starOf_eq_iff_above hn hsingle (paidAdj C j) (paidWeights C por root j) root b hD hKD
  by_cases h : (starOf hn (keep := keep) (paidAdj C j) (paidWeights C por root j) root b).val = D
  · rw [ite_eq_left h,ite_eq_left (hiff.mp h),
      chain_vol_eq hn C por L hc hK hT root pnn pone pused hlow j b]
    exact congrArg (massIn (paidAdj C j) (paidWeights C por root j) root b) h
  · rw [ite_eq_right h,ite_eq_right (fun h' => h (hiff.mpr h'))]

end Present

section Process
variable (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀) (hT : IsKruskal (-c) T)
  (root : Fin n)

/-- **Present masses at the special walls of the process.** At a special wall `D` of the process,
the chain pool of the common portions carries, in the paid directions with `A* = D`, exactly the
present mass at `D` read from above. -/
theorem procChain_present (R₀ : RetRule n) (z : ℝ) {D : Finset (Fin n)}
    (hD : D ∈ procWalls x root R₀ z) (hne : D.Nonempty) :
    ∑ j : Fin (Fintype.card C.Edge), ∑ b : Bool,
      (if (starOf hn (keep := procKeep x root R₀ z) (paidAdj C j)
          (paidWeights C (portionAt (T := T) C L hc hK) root j) root b).val = D
        then volume ((chainPoolAt hn (keep := procKeep x root R₀ z) (htop := procKeep_top x root R₀ z)
          (hsingle := procKeep_single x root R₀ z) C L hc hK hT root).a (Fin.castAdd _ j,b))
        else 0) =
      presentMass hn C (portionAt (T := T) C L hc hK) root (procKeep x root R₀ z) D :=
  chain_present hn C (portionAt (T := T) C L hc hK) root L hc hK hT _ _ _ _ hne
    (mem_specialCells.mp hD).1

end Process

end Reservations.Laminar
