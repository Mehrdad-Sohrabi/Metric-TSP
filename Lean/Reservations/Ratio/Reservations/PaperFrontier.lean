import Reservations.PaperSwitched

/-!
# From the raw §13 table to the actual two-test lists

All original marks are present. The supplementary row forces
retention of the lower test in the complementary case. A P incidence
forces retention of the corresponding upper test. The forbidden-plane
argument fixes the remaining partner orientation.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity
open Cover.CycleTree (Represents)
open scoped Classical
set_option maxHeartbeats 1800000
variable {I J A V Ω : Type} [AddCommGroup A] [Module F A] (D : System I J A)

structure Frontier (d : J → Bool) (H : Set A) where
  rows : H = D.ActiveRows d
  paths : ∀ j b, D.Outward H j b
  keep : ∀ j b, (paths j b).KeepsMarks

theorem frontier_exists [Fintype I] [Fintype A] {l : I → V × V} (hg : Represents l D.raw univ)
    (hh : D.Distinct) (g : D.Regular) (gen : D.EarlierGenerators)
    (d : J → Bool) {H : Set A} (eq : H = D.ActiveRows d) : Nonempty (D.Frontier d H) := by
  subst H
  choose p h using D.active_paths hg hh g gen d
  exact ⟨⟨rfl,p,h⟩⟩

namespace Frontier
variable {D} {d : J → Bool} {H : Set A} (P : D.Frontier d H)

theorem tested {j : J} {b : Bool} {a : A} (h : a ∈ (P.paths j b).tests) :
    a ∈ D.opposite (D.ActiveRows d) j b := by
  rw [←P.rows]
  exact (P.paths j b).lower a h

theorem retained {j k : J} {b : Bool} (low : D.Below (D.ht j) (D.mark k))
    (slot : ∃ t f, D.mark j + D.mark k = D.value t f)
    (target : D.value j (!b) + (D.mark j + D.mark k) ∈ D.ActiveRows d) :
    D.mark j + D.mark k ∈ (P.paths j b).tests := by
  have pair : D.LowSlot (D.ht j) (D.mark j + D.mark k) := by
    rw [add_comm]
    exact D.mark_sum_low low (by rw [add_comm]; exact slot)
  apply P.keep j b _ _ k
  · rw [←add_assoc,double_zero,zero_add]
  exact ⟨pair,by rw [P.rows];exact target⟩

theorem lower_test (hh : D.Distinct) (g : D.Regular)
    {j : J} (q : D.SinglePair j) (high : D.height (D.mark q.k) < D.ht q.i)
    (slot : ∃ t f, D.mark q.k + D.mark q.i = D.value t f) (nc : ¬D.NoComplement q.i q.k) :
    D.mark q.i + D.mark q.k ∈ (P.paths q.i q.b).tests := by
  obtain ⟨s,eq⟩ := D.supplement_exists hh g q high slot nc
  have low : D.Below (D.ht q.i) (D.mark q.k) :=
    fun t ht => (D.height_top g (hh.nz q.k)).1 t (by omega)
  apply P.retained low (by rw [add_comm];exact slot)
  rw [add_comm (D.mark q.i)]
  exact Or.inr ⟨j,s,by rw [SupplementRow.target,SupplementRow.test,eq]⟩

theorem upper_test (hh : D.Distinct) (g : D.Regular)
    {j : J} (q : D.SinglePair j)
    (slot : ∃ t f, D.mark q.k + D.mark q.i = D.value t f)
    (row : D.height (D.mark q.k) ≠ D.height (D.mark q.i) ∨
      ∃ l, D.mark l = D.value q.k (!q.c) + (D.mark q.k + D.mark q.i))
    (nc : ¬D.NoComplement q.k q.i) :
    D.mark q.k + D.mark q.i ∈ (P.paths q.k q.c).tests := by
  have low : D.Below (D.ht q.k) (D.mark q.i) :=
    fun t ht => D.mark_lower q.i t (q.earlier.le.trans ht)
  apply P.retained low slot
  rcases row with diff|⟨l,he⟩
  · exact (nc (D.separated_pair hh g slot diff)).elim
  exact Or.inl (Or.inl ⟨l,he.symm⟩)

theorem lone (hh : D.Distinct) (g : D.Regular) (good : D.Follows d)
    (j m k : J) (u a : Bool) (lt : D.ht k < D.ht m)
    (he : D.mark j = D.value m u + D.value k a) (hn : ¬D.Double j)
    (b : Bool) (mem : D.value m (!u) ∈ (P.paths j b).tests)
    (hr : D.Represented (D.mark m + D.value k a)) : D.mark m + D.value k a ∈ H := by
  rw [P.rows]
  exact D.active_lone hh g good lt he hn (P.tested mem) hr

variable [Fintype I] [Fintype J] [Fintype Ω]

theorem counts {l : I → V × V} (hg : Represents l D.raw univ) (hh : D.Distinct)
    (g : D.Regular) (M : D.SelectiveScan Ω)
    (tests : ∀ j b ω, (M.tests ω).opp j b = (P.paths j b).tests)
    {Z : D.Family} {N : J → Totals} (raw : SelectiveScan.RawCounts Z N) :
    M.SlotCounts Z N := by
  refine ⟨raw.loss,raw.low,raw.unrep,raw.categoryOne,?_⟩
  intro j q hz high upper lower pos
  obtain ⟨slot,counts⟩ := raw.high j q hz high upper lower pos
  refine ⟨slot,?_,?_⟩
  · intro nc ω
    rw [tests]
    exact P.lower_test hh g q high slot nc
  rcases counts with small|⟨le,row⟩
  · exact Or.inl small
  refine Or.inr ⟨le,?_,?_⟩
  · intro nc ω
    rw [tests]
    exact P.upper_test hh g q slot row nc
  intro _ ω m a u v am rep e mem _
  rw [tests] at mem
  have ne : e ≠ q.b := by
    intro bad
    subst e
    exact D.oriented_rows hg hh g d q high slot upper (P.tested mem)
  rw [bool_neP ne,Bool.not_not]

end Frontier
end Reservations.Selection.System
