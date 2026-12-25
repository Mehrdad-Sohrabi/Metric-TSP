import CloudJointMateFinishTime
import CloudJointRefundReadyTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The fixed occurrences before any switches. Every row of the ordinary
table contributes both of its labels and each piece contributes one. -/

namespace Reservations.Paper.Cable.Mate.Post
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Grid Assembly.Discount.Cutoff Spokes Flex
open Incidence Incidence.Plan Incidence.Plan.Interleaved
set_option maxHeartbeats 2250000
set_option maxRecDepth 12000
set_option quotPrecheck false


def fixedRows (b : Due.Trial) (E agenda : List Due.Entry) (ord : List PairRow) : Rows :=
  ((specials b E agenda).map Prod.fst ++ ord.reverse.map (·.2.1)) ++ ord.reverse.map (·.2.2)

def allRows (b : Due.Trial) (E : List Due.Entry) (initial : Rows) (agenda : List Due.Entry)
    (ord : List PairRow) : Rows :=
  initial ++ fixedRows b E agenda ord

noncomputable section
open scoped Classical
variable {n m k : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {h : ℝ} {i : Fin L.m} {J : Finset ℤ} {A : ∀ j, Board L j} {hh : h ∈ Set.Ioc 0 0.07204}
  {a : OldRows.Program} {Y : Forest} {es : Rows}
  {b : Due.Trial} {E agenda : List Due.Entry}
  {hc : IsMetric c} {hT : Bands.Greedy L.priorityKey T}
  {Z : ℤ → Piece (n+1) → Labels (n+1)}

variable {ord : List PairRow}

attribute [local irreducible] specials ordinary

theorem array_copies {α : Type} (a : Fin m → Label n) (f : Fin m → α) (r : α → Index)
    (ok : ∀ i, Names (a i) (r (f i))) :
    Copies (copies univ a) (((List.finRange m).map f).map r) := by
  have labels (is : List (Fin m)) :
      Copies ((is : Multiset (Fin m)).map a) ((is.map f).map r) := by
    induction is with
    | nil => exact .nil
    | cons i is ih => exact .add (ok i) ih
  have all : (univ : Finset (Fin m)).val = (List.finRange m : Multiset (Fin m)) := by
    have eq : (List.finRange m).toFinset = univ := by ext i;simp
    rw [←eq,List.toFinset_val,List.dedup_eq_self.mpr (List.nodup_finRange m)]
  rw [copies,all]
  exact labels _

local notation "ℱ" => family J A hh hc hT
local notation "ℛ" => Quotient.cartRun J A hh hT W hc Z (cart J A hh W)
local notation "σ" => Assembly.Discount.Cutoff.sequence J A hh hc hT


theorem fixedRows_spec (stock : Due.Stock J A hh E) (ok : OldRows.Good W b.1)
    (sim : Due.Simulates d J h b.2) (listed : Listed J A hh Y)
    (v : Assembly.Discount.Cutoff.Valid (ℱ) Z)
    (order : ∃ g, agenda = (List.finRange _).map g ∧
      ∀ i, Due.Assigned J A hh hc hT (g i) (σ i))
    (eq : ord = ordinary b.1 Y) :
    Copies (fixedLinks (ℛ v).extra) (fixedRows b E agenda ord) := by
  obtain ⟨f,feq,fit⟩ := special_list (v:=v) stock ok sim order
  obtain ⟨p,rows,peq⟩ := ordinary_spec (v:=v) ok listed
  rw [fixedRows,feq,eq,peq,MarkerBuild.descending_reverse]
  exact ((array_copies (ℛ v).extra.edge f Prod.fst (fun i => (fit i).1)).append
    (array_copies (ℛ v).plan.a p (·.2.1) rows.first)).append
      (array_copies (ℛ v).plan.b p (·.2.2) rows.second)

theorem allRows_spec (stock : Due.Stock J A hh E) (ok : OldRows.Good W b.1)
    (sim : Due.Simulates d J h b.2) (listed : Listed J A hh Y)
    (v : Assembly.Discount.Cutoff.Valid (ℱ) Z)
    (init : Copies (ℛ v).extra.core es)
    (order : ∃ g, agenda = (List.finRange _).map g ∧
      ∀ i, Due.Assigned J A hh hc hT (g i) (σ i))
    (eq : ord = ordinary b.1 Y) :
    Copies ((ℛ v).extra.core + fixedLinks (ℛ v).extra) (allRows b E es agenda ord) :=
  init.append (fixedRows_spec stock ok sim listed v order eq)

theorem loopless {P : Plan n m} (X : Interleaved P k) :
    ∀ e ∈ X.core + fixedLinks X, ¬e.IsDiag := by
  intro e he
  rw [fixedLinks] at he
  rcases Multiset.mem_add.mp he with h|h
  · exact X.loopless _ h
  rcases Multiset.mem_add.mp h with h|h
  · rcases Multiset.mem_add.mp h with h|h
    · obtain ⟨i,_,rfl⟩ := mem_copies.mp h
      exact X.reserved i
    obtain ⟨i,_,rfl⟩ := mem_copies.mp h
    exact P.no_loop i (.inl rfl)
  obtain ⟨i,_,rfl⟩ := mem_copies.mp h
  exact P.no_loop i (.inr (.inl rfl))
end
end Reservations.Paper.Cable.Mate.Post
#print axioms Reservations.Paper.Cable.Mate.Post.allRows_spec
