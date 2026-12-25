import Reservations.ChainHeads
import Reservations.RetentionProcess
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# The designated heads are decided from above

The chain of a direction descends through discarded cells and stops at the first retained one
(head:chain). So whether it stops at a cell `D` depends only on the retention of `D` and of the
cells strictly containing `D`. Hence the paper's present masses at `D`, the masses of the
directions with `A* = D`, are read from above, and retention rules stated with them are local rules
of the downward process (`RetRule.Local`).

* `Family.chain_congr`: two retentions that keep the end `D` of a chain and agree on the strict
  supersets of `D` have the same chain end;
* `aboveKeep K D`: keep `D`, the strict supersets of `D` kept by `K`, and the singletons;
  `aboveKeep_congr`: it reads `K` only on the strict supersets of `D`;
* `RetRule.local_of_above`: a rule reading the retention only through `aboveKeep K D` is local;
* `starOf_congr`, `starOf_eq_iff_above`: under a retention `K` keeping `D`, the directions with
  `A* = D` are those whose chain for `aboveKeep K D` ends at `D`;
* `procWalls_above`, `procHead_iff`: on the retention of the downward process with such a rule,
  every special wall satisfies the rule with the heads read from above, and these are its heads.
-/
noncomputable section
namespace Reservations.Laminar
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open scoped Classical

namespace Family
variable {n : ℕ} {L : Family n} {w : Finset (Fin n) → ℝ}

/-- One step of the chain reads the retention only at the current cell. -/
theorem chainNext_congr_keep {K K' : Finset (Fin n) → Prop} {p : L.Node} (h : K p.val ↔ K' p.val) :
    L.chainNext K w p = L.chainNext K' w p := by
  unfold chainNext
  by_cases hk : K p.val
  · simp only [hk, h.mp hk, ↓reduceIte]
  · simp only [hk, mt h.mpr hk, ↓reduceIte]

/-- The cells of a chain decrease. -/
theorem chainSeq_anti {K : Finset (Fin n) → Prop} (hsK : ∀ v, K {v}) (p : L.Node) {i k : ℕ}
    (hik : i ≤ k) : L.chainSeq K w p k ≤ L.chainSeq K w p i := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hik
  clear hik
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    rw [← add_assoc,chainSeq_succ]
    exact (chainNext_le hsK _).trans ih

/-- **The chain down to a cell reads only the cells containing it.** -/
theorem chainSeq_congr {K K' : Finset (Fin n) → Prop} (hsK : ∀ v, K {v}) (p : L.Node) {k : ℕ}
    (hag : ∀ E, (L.chainSeq K w p k).val ⊆ E → (K E ↔ K' E)) :
    ∀ i ≤ k, L.chainSeq K' w p i = L.chainSeq K w p i := by
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [chainSeq_succ,chainSeq_succ,ih (by omega)]
    exact (chainNext_congr_keep (hag _ (L.le_iff.mp (chainSeq_anti hsK p (by omega))))).symm

/-- **The end of a chain is decided from above.** A retention keeping the end `D` of the chain of
`K` and agreeing with `K` on the strict supersets of `D` has the same chain end. -/
theorem chain_congr {K K' : Finset (Fin n) → Prop} (hsK : ∀ v, K {v}) (p : L.Node)
    (hK' : K' (L.chain K w p).val)
    (hag : ∀ E, (L.chain K w p).val ⊂ E → (K E ↔ K' E)) :
    L.chain K' w p = L.chain K w p := by
  have hK : K (L.chain K w p).val := chain_keep hsK p
  refine chainSeq_congr hsK p (k := p.val.card) (fun E hE => ?_) _ le_rfl
  by_cases e : (L.chain K w p).val = E
  · rw [← e]
    exact ⟨fun _ => hK',fun _ => hK⟩
  · exact hag E (Finset.ssubset_iff_subset_ne.mpr ⟨hE,e⟩)

end Family

section Above
variable {n : ℕ}

/-- The retention seen from a cell `D`: keep `D`, the strict supersets of `D` kept by `K`, and the
singletons. -/
def aboveKeep (K : Finset (Fin n) → Prop) (D : Finset (Fin n)) : Finset (Fin n) → Prop :=
  fun E => E = D ∨ (D ⊂ E ∧ K E) ∨ E.card = 1

theorem aboveKeep_single (K : Finset (Fin n) → Prop) (D : Finset (Fin n)) (v : Fin n) :
    aboveKeep K D {v} :=
  .inr (.inr (card_singleton v))

theorem aboveKeep_self (K : Finset (Fin n) → Prop) (D : Finset (Fin n)) : aboveKeep K D D :=
  .inl rfl

/-- Above a nonempty cell, the retention seen from it is `K`. -/
theorem aboveKeep_above {K : Finset (Fin n) → Prop} {D E : Finset (Fin n)} (hD : D.Nonempty)
    (h : D ⊂ E) : aboveKeep K D E ↔ K E := by
  have hne : D ≠ E := (Finset.ssubset_iff_subset_ne.mp h).2
  have hc : E.card ≠ 1 := by
    have h1 := Finset.card_lt_card h
    have h2 := hD.card_pos
    omega
  constructor
  · rintro (e|⟨-,hk⟩|e)
    · exact absurd e.symm hne
    · exact hk
    · exact absurd e hc
  · exact fun hk => .inr (.inl ⟨h,hk⟩)

/-- The retention seen from `D` reads `K` only on the strict supersets of `D`. -/
theorem aboveKeep_congr {K K' : Finset (Fin n) → Prop} {D : Finset (Fin n)}
    (h : ∀ E, D ⊂ E → (K E ↔ K' E)) : aboveKeep K D = aboveKeep K' D := by
  funext E
  apply propext
  unfold aboveKeep
  constructor
  · rintro (h1|⟨h1,h2⟩|h1)
    · exact .inl h1
    · exact .inr (.inl ⟨h1,(h E h1).mp h2⟩)
    · exact .inr (.inr h1)
  · rintro (h1|⟨h1,h2⟩|h1)
    · exact .inl h1
    · exact .inr (.inl ⟨h1,(h E h1).mpr h2⟩)
    · exact .inr (.inr h1)

/-- **Rules read from above are local.** -/
theorem RetRule.local_of_above (Φ : Finset (Fin n) → (Finset (Fin n) → Prop) → Prop) :
    RetRule.Local (fun K D => Φ D (aboveKeep K D)) := by
  intro K K' D h
  simp only [aboveKeep_congr h]

end Above

section Star
variable {n : ℕ} {c x : Vec n} {d : Bands c x} (hn : 0 < n)

/-- **`A*` is decided from above**: a retention keeping `A*` and agreeing on its strict supersets
has the same `A*`. -/
theorem starOf_congr {K K' : Finset (Fin n) → Prop} (hsK : ∀ v, K {v}) (A : Adjacency d)
    (f : Label n → ℝ) (root : Fin n) (b : Bool)
    (hK' : K' (starOf hn (keep := K) A f root b).val)
    (hag : ∀ E, (starOf hn (keep := K) A f root b).val ⊂ E → (K E ↔ K' E)) :
    starOf hn (keep := K') A f root b = starOf hn (keep := K) A f root b :=
  Family.chain_congr hsK _ hK' hag

/-- **The heads at a cell are read from above.** Under a retention `K` keeping a nonempty cell
`D`, the chain of a direction ends at `D` exactly when its chain for `aboveKeep K D` does. -/
theorem starOf_eq_iff_above {K : Finset (Fin n) → Prop} (hsK : ∀ v, K {v}) (A : Adjacency d)
    (f : Label n → ℝ) (root : Fin n) (b : Bool) {D : Finset (Fin n)} (hD : D.Nonempty)
    (hKD : K D) :
    (starOf hn (keep := K) A f root b).val = D ↔
      (starOf hn (keep := aboveKeep K D) A f root b).val = D := by
  constructor
  · intro h
    rw [starOf_congr hn hsK A f root b (by rw [h]; exact aboveKeep_self K D)
      (fun E hE => by rw [h] at hE; exact (aboveKeep_above hD hE).symm)]
    exact h
  · intro h
    rw [starOf_congr hn (aboveKeep_single K D) A f root b (by rw [h]; exact hKD)
      (fun E hE => by rw [h] at hE; exact aboveKeep_above hD hE)]
    exact h

end Star

section Process
variable {n : ℕ}

/-- **Special walls of a rule read from above.** For the rule `Φ` read through the retention seen
from the wall, every special wall of the process is eligible and satisfies `Φ` for the final
retention seen from it. -/
theorem procWalls_above (x : Vec n) (root : Fin n)
    (Φ : Finset (Fin n) → (Finset (Fin n) → Prop) → Prop) (z : ℝ) {D : Finset (Fin n)}
    (hD : D ∈ procWalls x root (fun K D => Φ D (aboveKeep K D)) z) :
    root ∉ D ∧ 2 + Retention.eta z < cutSum (splitPoint x root) (Family.lift D) ∧
      Φ D (aboveKeep (procKeep x root (fun K D => Φ D (aboveKeep K D)) z) D) :=
  procWalls_rule x root (RetRule.local_of_above Φ) z hD

/-- **The heads at a special wall are read from above**: on the process retention, a direction has
`A* = D` at a special wall `D` exactly when its chain for the retention seen from `D` ends at
`D`. -/
theorem procHead_iff {c x : Vec n} {d : Bands c x} (hn : 0 < n) (root : Fin n) (R₀ : RetRule n)
    (z : ℝ) {D : Finset (Fin n)} (hD : D ∈ procWalls x root R₀ z) (hne : D.Nonempty)
    (A : Adjacency d) (f : Label n → ℝ) (b : Bool) :
    (starOf hn (keep := procKeep x root R₀ z) A f root b).val = D ↔
      (starOf hn (keep := aboveKeep (procKeep x root R₀ z) D) A f root b).val = D :=
  starOf_eq_iff_above hn (procKeep_single x root R₀ z) A f root b hne (mem_specialCells.mp hD).1

end Process

end Reservations.Laminar
