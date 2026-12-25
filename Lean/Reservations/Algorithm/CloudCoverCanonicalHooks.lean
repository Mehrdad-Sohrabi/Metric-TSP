import CloudCoverCanonicalOffsets
import CloudCoverFairProgram
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Compute the exact number of coordinates and attach an address
to every chord. The empty chord family still has a test at zero. -/
namespace Reservations.Paper.DirectedLP.PhysicalData
open Fair

abbrev Hook := ℕ × Wire

def full (s : Sheet) := trees s ++ chords s

def hooked (s : Sheet) (i : ℕ) : Hook :=
  (offset s i,mate s.1 ((leftRows s.2).getD i default))

def added (s : Sheet) (i : ℕ) : Hook := (i,loose s i)

def hooks (s : Sheet) :=
  (List.range (leftRows s.2).length).map (hooked s) ++
  (List.range s.2.2.length).map (added s)

def maxima (v : Bits) := v.filter fun i => !(v.any fun j => decide (i < j))

def width (s : Sheet) := (maxima ((hooks s).map Prod.fst)).headD 0 + 1

def cell (s : Sheet) (w v : Wire) :=
  if (trees s).contains w then crosses s w v else v.1 == w.1

def bitAt (s : Sheet) (w : Wire) (i : ℕ) :=
  (hooks s).any fun a => (a.1 == i) && cell s w a.2

def form (s : Sheet) (w : Wire) := (List.range (width s)).filter (bitAt s w)

end Reservations.Paper.DirectedLP.PhysicalData
noncomputable section
namespace Reservations.Paper.DirectedLP.PhysicalData
open Finset TSPGap Cover Cover.CycleTree Purchase Paths.Graphic
open scoped Classical
set_option maxHeartbeats 1750000
set_option maxRecDepth 9200

variable {n m : ℕ} {K : Type} [Fintype K] {G : Groups n (Fin m) K}
    {u : Grouped} {c : Vec n} {budget : ℝ}

open Fair

theorem max_id {α : Type} [Fintype α] {v : Bits} {f : α → ℕ} (h : Lists v f) :
    (maxima v).headD 0 = univ.sup f := by
  have mem (z : ℕ) : z ∈ maxima v ↔ (∃ i, f i = z) ∧ ∀ j, f j ≤ z := by
    simp [maxima,h.mem_iff, List.any_eq_true]
  cases hv : maxima v with
  | nil =>
    have empty : (univ : Finset α) = ∅ := by
      by_contra hn
      obtain ⟨x,_,hx⟩ := exists_max_image _ f (Finset.nonempty_iff_ne_empty.mpr hn)
      have hm := (mem (f x)).mpr ⟨⟨x,rfl⟩,fun j => hx j (mem_univ _)⟩
      rw [hv] at hm
      exact List.not_mem_nil hm
    rw [empty]; rfl
  | cons z r =>
    obtain ⟨⟨i,rfl⟩,hi⟩ := (mem z).mp (by simp [hv])
    exact le_antisymm (le_sup (mem_univ i)) (Finset.sup_le (fun j _ => hi j))

namespace Record
variable (P : Record G u)

abbrev D := P.ordered.system
abbrev OwnersOf := Owners P.A.basis P.f

def wire := Sum.elim P.branch P.cord

theorem wire_id (i) : (P.wire i).1 = P.name i := by cases i <;> rfl

theorem wire_listing : Lists (full (n,u)) P.wire :=
  sum_lists P.tree_listing P.chord_listing

theorem hooked_eq (i : Fin m) : hooked (n,u) (P.group i).val =
    (P.index (.inl i),P.cord (.inl i)) := by
  unfold hooked
  dsimp only
  rw [P.group_id,P.offset_eq]
  exact congrArg (Prod.mk _) (P.mate_eq i)

theorem added_eq (e : Aux K) : added (n,u) (P.pos (auxBox e)).val =
    (P.index (.inr e),P.cord (.inr e)) := by
  unfold added
  rw [P.loose_eq]
  rfl

theorem hook_listing : Lists (hooks (n,u)) (fun i => (P.index i,P.cord i)) := by
  refine sum_lists ?_ ?_
  · simpa only [P.hooked_eq] using! (lists_range P.group).map (hooked (n,u))
  simpa only [Equiv.trans_apply,P.added_eq] using!
    (lists_range (auxBox.trans P.pos)).map (added (n,u))

theorem width_eq : width (n,u) = P.D.n :=
  congrArg (· + 1) (max_id (P.hook_listing.map Prod.fst))

theorem below (a : (Fin m ⊕ Aux K) → F) : P.D.Below P.D.n a := by
  intro k hk
  have hn : ¬ ∃ j, P.index j = k := by
    rintro ⟨j,rfl⟩
    exact Nat.not_succ_le_self _ (hk.trans (le_sup (mem_univ j)))
  change testAt P.index k a = 0
  simp [testAt,hn]; rfl

end Record
end Reservations.Paper.DirectedLP.PhysicalData
#print axioms Reservations.Paper.DirectedLP.PhysicalData.Record.width_eq
