import CloudFlexTree
import Reservations.CloudJointTrees
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # A graph program for the simultaneous cable exchanges

Graphs use binary vertex indices with both directions of each edge.
The vertex list fixes the number of passes. Each priority compares
the number of required stages missing a label, then its label number.
The stage table may be in any order. -/
namespace Reservations.Paper.Cable
open Flex Finset TSPGap RecursiveTSP RecursiveTSP.Price Paths.Graphic SimpleGraph
set_option maxHeartbeats 950000
set_option maxRecDepth 8000

abbrev Rows := List Index
abbrev Stages := List Rows
abbrev Job := Tree × Stages

def tie (e : Index) :=
  if decide (e.1 < e.2) then e.2 * e.2 + e.1
  else if decide (e.2 < e.1) then e.1 * e.1 + e.2
  else e.1 * e.1 + e.1 + e.1

def absent (C : Stages) (e : Index) :=
  (C.filter fun row => !(row.contains e)).length

def lower (C : Stages) (e f : Index) :=
  decide (absent C f < absent C e) ||
    (decide (absent C f = absent C e) && decide (tie f < tie e))

def earlier (J : Job) (e : Index) : Tree :=
  (J.1.1, J.1.2.filter (lower J.2 e))

def takeEdge (J : Job) (e : Index) : Bool :=
  !((layer (earlier J e) (e.1,e.1) e.1 (earlier J e).1.length).contains e.2)

def select (J : Job) : Rows := J.1.2.filter (takeEdge J)

def Records {n : ℕ} (F : Labels n) (L : Rows) : Prop :=
  ∀ u v : Fin n, (u.val,v.val) ∈ L ↔ s(u,v) ∈ F

noncomputable section
open scoped Classical
variable {n : ℕ} {F : Labels n} {L : Rows} {C : Finset (Labels n)}
  {S : List (Labels n)} {code : Labels n → Rows} {J : Job}

theorem tie_eq (u v : Fin n) : tie (u.val,v.val) = Scan.number s(u,v) := by
  change tie (u.val,v.val) = Nat.pair (min u.val v.val) (max u.val v.val)
  rcases lt_trichotomy u.val v.val with h|h|h
  · simp [tie,Nat.pair,min_eq_left h.le,max_eq_right h.le,h]
  · simp [tie,Nat.pair,h]
  simp [tie,Nat.pair,min_eq_right h.le,max_eq_left h.le,h.not_gt,h]

theorem absent_eq (rows : ∀ A, Records A (code A)) (unique : S.Nodup) (u v : Fin n) :
    absent (S.map code) (u.val,v.val) =
      (S.toFinset.filter fun A => s(u,v) ∉ A).card := by
  let p := fun A : Labels n => decide (s(u,v) ∉ A)
  have eq : ((S.map code).filter fun row => !(row.contains (u.val,v.val))) =
      (S.filter p).map code := by
    rw [List.filter_map]
    congr 2
    funext A
    simp [p,rows A u v]
  rw [absent,eq,List.length_map,←List.toFinset_card_of_nodup (unique.filter p)]
  apply congrArg Finset.card
  ext A
  simp [p]

theorem earlier_spec (rows : ∀ A, Records A (code A)) (unique : S.Nodup)
    (rep : Records F J.1.2) (stages : J.2 = S.map code) (u v : Fin n) :
    Records (Scan.prior (Scan.chainKey S.toFinset Scan.number) F s(u,v))
      (earlier J (u.val,v.val)).2 := by
  intro i j
  simp only [earlier,List.mem_filter,rep i j,stages,lower,absent_eq rows unique,
    tie_eq,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,Scan.prior,mem_filter,
    Scan.chainKey,Prod.Lex.lt_iff,ofLex_toLex]

theorem prior_connected (wf : F ⊆ TSPGap.edgeFinset n) (rep : Records F L)
    (V : Cells) (count : V.length = n) (u v : Fin n) :
    v.val ∈ layer (V,L) (u.val,u.val) u.val V.length ↔ (edgeGraph F).Reachable u v := by
  refine reached (H:=(V,L)) (a:=(u.val,u.val)) count ?_ u v
  intro i j
  have noLoop (h : s(i,j) ∈ F) : i ≠ j := by simpa [TSPGap.edgeFinset] using wf h
  by_cases same : i = j
  · subst j
    have no : s(i,i) ∉ F := fun h => noLoop h rfl
    simp [adjacent,rep i i,no]
  have ne : i.val ≠ j.val := fun eq => same (Fin.ext eq)
  have neq : (i.val,j.val) ≠ (u.val,u.val) := fun e =>
    ne ((congrArg Prod.fst e).trans (congrArg Prod.snd e).symm)
  have neq' : (j.val,i.val) ≠ (u.val,u.val) := fun e =>
    ne ((congrArg Prod.snd e).trans (congrArg Prod.fst e).symm)
  simp only [adjacent,Bool.and_eq_true,List.contains_iff_mem,bne_iff_ne,rep i j,
    edgeGraph_adj]
  exact ⟨fun h => ⟨h.1,same⟩,fun h => ⟨h.1,neq,neq'⟩⟩

theorem select_spec (wf : F ⊆ TSPGap.edgeFinset n) (rows : ∀ A, Records A (code A))
    (unique : S.Nodup) (rep : Records F J.1.2)
    (count : J.1.1.length = n) (stages : J.2 = S.map code) :
    Records (Scan.build S.toFinset F) (select J) := by
  intro u v
  have reach := prior_connected ((filter_subset _ _).trans wf)
    (earlier_spec rows unique rep stages u v) J.1.1 count u v
  simp only [select,List.mem_filter,rep u v,takeEdge,Bool.not_eq_true',← Bool.not_eq_true,
    List.contains_iff_mem,Scan.build,Scan.select,mem_filter,Scan.correct]
  exact and_congr_right fun _ => not_congr reach

end
end Reservations.Paper.Cable
#print axioms Reservations.Paper.Cable.select_spec
