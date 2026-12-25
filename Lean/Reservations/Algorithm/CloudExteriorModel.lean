import CloudExteriorPlace
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Conditional gain invariant for the two descending sweeps. -/
noncomputable section
namespace Reservations.Exterior.Code
open Finset TSPGap Trees Exchange Paper.Flex Paper.SmallCut RecursiveTSP.Pricing
open MetricTSP (edgeVec)
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 9200

abbrev Item := Line × List Line

def install (n : ℕ) (costs : List ℚ) (book : List Pair) (A : List Bundle) (r : Line) (a : Edit) :=
  if a.1 then writeBundle n costs book A r a :: A else A

def advance (counter : Counter) (nine : Bool) (g : Single) (out : List Bool)
    (A : List Bundle) (p : Item) :=
  install g.1.1 g.2.1 (decode g.1.1 out) A p.1
    (preferred counter nine g out (freshList A) p.2 p.1)

variable {n : ℕ} {xs costs : List ℚ} {P : Cell} {K : Cells} {s : ℚ}
  {B : Finset (Shore (n+1))} {L : RegionList (edgeVec (n+1) costs) (edgeVec (n+1) xs) B}
  {T : Sample n} {i j : RootLabel n} {A : List Bundle}
  {R : Finset (Shore (n+1))} {nine : Bool} {counter : Counter} {D Z : List Line}
local notation "M" => members (n+1)
local notation "xvec" => edgeVec (n+1) xs
local notation "sampleCode" => ((T,i,j) : Outcome n)
local notation "C" => RegionList.proposals L T i j
local notation "bk" => decode n (responses sampleCode)
local notation "line" => ((s,P,K) : Line)
local notation "program" => (((n,xs),costs,D) : Single)

def Bound (L : RegionList (edgeVec (n+1) costs) xvec B)
    (hx : xvec ∈ subtourLP (n+1)) (T : Sample n) (i j : RootLabel n)
    (nine : Bool) (R : Finset (Shore (n+1))) (A : List Bundle) : Prop :=
  ∃ S ⊆ B, ∃ h : Snapshot T i j S (L.proposals T i j) costs (decode n (responses (T,i,j))) A,
    (∀ Q ∈ S, ∀ P ∈ R, Q ≠ P ∧ P.card ≤ Q.card) ∧
    (nine = true → h.run.extras = 0) ∧
    objective L hx T i j nine B 0 ≤ h.paid xs nine + objective L hx T i j nine R h.run.extras

attribute [local irreducible] decode reserve replay preferred objective orders wages
variable {hx : edgeVec (n+1) xs ∈ subtourLP (n+1)}
theorem Bound.next (state : Bound L hx T i j nine R A)
    (spec : Counts counter) (hn : 2 ≤ n) (q : Agenda L D Z line R) :
    Bound L hx T i j nine (R.erase (M P))
      (advance counter nine program (responses sampleCode) A (line,Z)) := by
  obtain ⟨S,sub,h,sep,clear,goal⟩ := state
  have hp : M P ∈ R := q.entry
  have newP : M P ∉ S := fun hP => (sep _ hP _ hp).1 rfl
  have order (Q) (hq : Q ∈ S) : ¬ Q ⊂ M P :=
    fun lt => (not_lt_of_ge (sep _ hq _ hp).2) (card_lt_card lt)
  have sep' (Q) (hq : Q ∈ S) (U) (hu : U ∈ R.erase (M P)) : Q ≠ U ∧ U.card ≤ Q.card :=
    sep Q hq U (mem_of_mem_erase hu)
  let a := preferred counter nine program (responses sampleCode) (freshList A) Z line
  obtain ⟨mem,pay⟩ := preferred_spec hx spec hn q h.past clear (a:=a) rfl
  change Bound L hx T i j nine _ (install n costs bk A line a)
  rcases (ordered_edit (o:=sampleCode) hx (decoded sampleCode) q.row h.past).mp mem with
    idle | ⟨U,_,actU,d,eq,b,legal,g,hg,active⟩
  · rw [idle] at pay ⊢
    have step := pay 0 ⟨[],rfl,rfl⟩
    rw [show wages nine n xs costs bk line skipEdit = 0 by rw [wages];rfl,Rat.cast_zero,
      zero_add,add_zero] at step
    exact ⟨S,sub,h,sep',clear,goal.trans (add_le_add_right step _)⟩
  rw [active] at pay ⊢
  obtain ⟨h',more,earned⟩ := place (K:=K) h sub (q.sub hp) newP actU order d eq legal hg
  refine ⟨insert (M P) S,insert_subset (q.sub hp) sub,h',?_,?_,?_⟩
  · intro Q hq V hv
    rcases mem_insert.mp hq with rfl|hq
    · exact ⟨(mem_erase.mp hv).1.symm,q.largest V (mem_of_mem_erase hv)⟩
    exact sep' Q hq V hv
  · intro yes
    have no : b = false := by simp [permitted,yes] at legal; exact legal.2
    rw [more,clear yes,no,addition,if_neg (by decide),add_zero]
  rw [more]
  have step := pay (addition b g) (fresh_eq b g)
  exact goal.trans ((add_le_add_right step _).trans (by rw [←add_assoc]; exact add_le_add_left earned _))

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.Bound.next
