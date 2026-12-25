import CloudWallPioneerTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Select the first label in the prescribed unordered edge order,
allowing either orientation and an arbitrary payload. -/
namespace Reservations.Paper.Due
open TSPGap Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Flex Cable Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 950000
set_option maxRecDepth 9400

def canonical (e : Index) := if e.2 < e.1 then e.swap else e

variable {α : Type}
def cheaperLabel (name : α → Index) (a b : α) :=
  priorIndex (canonical (name b)) (canonical (name a))

def minimalLabel (name : α → Index) (xs : List α) (a : α) :=
  (xs.filter (cheaperLabel name a)).isEmpty

def smallest (name : α → Index) (xs : List α) (fallback : α) :=
  (xs.filter (minimalLabel name xs)).getD 0 fallback

section
attribute [local irreducible] encPair encList encRat encNat encUnary encBool priorIndex
theorem canonical_poly : ComputableInPolyTime canonical indexCode indexCode := by
  have p := id' (encIn:=indexCode)
  exact ite_decide (binary_lt' p.snd' p.fst') (p.snd'.prod p.fst') p

attribute [local irreducible] canonical

theorem smallest_poly {name : α → Index} {c : α ↪ List Bool}
    (hn : ComputableInPolyTime name c indexCode) (fallback : α) :
    ComputableInPolyTime (fun xs => smallest name xs fallback) (encList c) c := by
  have key := canonical_poly.comp hn
  have test := priorIndex_poly.comp ((key.comp (snd c c)).prod (key.comp (fst c c)))
  have y := filterWith test (snd (encList c) c) (fst (encList c) c)
  have sel := filterWith ((listIsEmpty' c).comp y) id' id'
  exact listGetD_binary (encA:=c) fallback sel (const 0)
end

noncomputable section
open scoped Classical
variable {n : ℕ} {e f : Label n} {a b : α} {name : α → Flex.Index}
  {S : Labels n} {xs : List α}

theorem canonical_eq {e : Label n} {a : Flex.Index} (p : Names e a) :
    canonical a = names (ofLex (Incidence.edgeCode e)) := by
  obtain ⟨u,v,rfl,rfl⟩ := p
  change (if v.val < u.val then (v.val,u.val) else (u.val,v.val)) =
    ((min u v).val,(max u v).val)
  rcases lt_or_ge v u with lt|ge
  · rw [ite_eq_left (show v.val < u.val from lt),min_eq_right lt.le,max_eq_left lt.le]
  rw [ite_eq_right (not_lt.mpr (show u.val ≤ v.val from ge)),min_eq_left ge,max_eq_right ge]

theorem cheaperLabel_iff (ha : Names e (name a)) (hb : Names f (name b)) :
    cheaperLabel name a b = true ↔ Incidence.edgeCode f < Incidence.edgeCode e := by
  rw [cheaperLabel,canonical_eq ha,canonical_eq hb]
  simp only [priorIndex,Bool.or_eq_true,Bool.and_eq_true,names,Prod.Lex.lt_iff,
    Fin.ext_iff,Fin.lt_def]
  grind

theorem smallest_record (fallback : α)
    (safe : ∀ a ∈ xs, ∃ e ∈ S, Names e (name a))
    (all : ∀ e ∈ S, ∃ a ∈ xs, Names e (name a)) (ne : S.Nonempty) :
    smallest name xs fallback ∈ xs ∧
      ∀ a ∈ xs, cheaperLabel name (smallest name xs fallback) a ≠ true := by
  obtain ⟨e,m,le⟩ := exists_min_image _ Incidence.edgeCode ne
  obtain ⟨a,ha,v⟩ := all e m
  have win : a ∈ xs.filter (minimalLabel name xs) := by
    refine List.mem_filter.mpr ⟨ha,?_⟩
    rw [minimalLabel,List.isEmpty_iff,List.filter_eq_nil_iff]
    intro b hb lt
    obtain ⟨f,hf,u⟩ := safe _ hb
    exact (le f hf).not_gt ((cheaperLabel_iff v u).mp lt)
  have h := List.mem_filter.mp (Receipt.head_mem fallback a win)
  rw [minimalLabel,List.isEmpty_iff,List.filter_eq_nil_iff] at h
  exact h

theorem smallest_spec (fallback : α)
    (safe : ∀ a ∈ xs, ∃ e ∈ S, Names e (name a))
    (all : ∀ e ∈ S, ∃ a ∈ xs, Names e (name a)) (ne : S.Nonempty) :
    ∃ e ∈ S, Names e (name (smallest name xs fallback)) ∧
      ∀ f ∈ S, Incidence.edgeCode e ≤ Incidence.edgeCode f := by
  obtain ⟨m,least⟩ := smallest_record fallback safe all ne
  obtain ⟨e,he,v⟩ := safe _ m
  refine ⟨e,he,v,?_⟩
  intro f hf
  obtain ⟨a,ha,u⟩ := all _ hf
  exact le_of_not_gt fun lt => least a ha ((cheaperLabel_iff v u).mpr lt)
end
end Reservations.Paper.Due
#print axioms Reservations.Paper.Due.smallest_spec
#print axioms Reservations.Paper.Due.smallest_poly
