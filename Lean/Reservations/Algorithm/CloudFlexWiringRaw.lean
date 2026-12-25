import CloudFlexWiringGlobal
import CloudKeepCredit
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Encoding regional deletion logs without supplying child indices

Each region receives its child list, all original adjacencies, the
block forest, requested directed contacts, and a list of deletions.
A deletion names the remainder and the two removed cells. A contact is
assigned to its deletion by testing the source. No routing, ordering or
deduplication of the prescribed contacts is required.
-/
namespace Reservations.Paper.Attach
open Finset TSPGap RecursiveTSP RecursiveTSP.Price Paths.Graphic Assembly
open Bands Bands.Region Grid Laminar SmallCut Flex Cable
set_option maxHeartbeats 1400000
set_option maxRecDepth 7500

abbrev Delete := Cells × Cells
abbrev RegionData := (Cells × Sides) × (Sides × Sides) × List Delete

def localNumbers (n : ℕ) (U X : Cells) :=
  (List.range U.length).filter fun i => listedIn n X (U.getD i [])

def localPairs (n : ℕ) (U : Cells) (E : Sides) :=
  (indices U.length).filter (localLink n U E)

def logEntry (n : ℕ) (U : Cells) (E : Rows) (a : Delete) : Entry :=
  let ends := localNumbers n U a.2
  (localNumbers n U a.1,ends,E.filter fun e => ends.contains e.1)

def regional (n : ℕ) (D : RegionData) : Input :=
  let U := distinctCells n D.1.1
  ((U,localPairs n U D.1.2),localPairs n U D.2.1.1,
    D.2.2.map (logEntry n U (localPairs n U D.2.1.2)))

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
    {q : Schedule R R.children} {ι : Type} [Fintype ι] {Q : q.TimedContacts ι}
    {B : q.BlockTrees} {σ : Equiv.Perm (Fin R.children.card)}
    {U X : Cells} {E : Sides} {a : Delete} {s : Step n}

def Identifies (n : ℕ) (E : Sides) (A B : Piece n) : Prop :=
  ∃ e ∈ E, members n e.1 = A ∧ members n e.2 = B

def ListsEdges (R : d.Region) (T : Labels R.children.card) (E : Sides) : Prop :=
  ∀ i j, Identifies n E (R.childAt i) (R.childAt j) ↔ s(i,j) ∈ T

structure DeleteFor (s : Step n) (a : Delete) : Prop where
  rest : (a.1.map (members n)).toFinset = s.rest
  ends : (a.2.map (members n)).toFinset = s.ends

structure Indexing (R : d.Region) (U : Cells) (σ : Equiv.Perm (Fin R.children.card)) : Prop where
  size : U.length = R.children.card
  labels : ∀ i : Fin R.children.card, members n (U.getD i.val []) = R.childAt (σ i)

theorem Indexing.edges (h : Indexing R U σ) {T : Labels R.children.card}
    (he : ListsEdges R T E) : Records (encoded σ T) (localPairs n U E) := by
  intro i j
  simp only [localPairs,List.mem_filter,indices_iff,h.size,i.isLt,j.isLt,and_self,true_and,
    localLink_iff,h.labels,encoded_edge]
  exact he _ _

theorem Indexing.members (h : Indexing R U σ) {S : Finset (Piece n)}
    (hx : (X.map (SmallCut.members n)).toFinset = S) (i : Fin R.children.card) :
    i.val ∈ localNumbers n U X ↔ R.childAt (σ i) ∈ S := by
  rw [localNumbers,List.mem_filter,List.mem_range,h.size,and_iff_right i.isLt,
    listedIn_iff,h.labels,← hx,List.mem_toFinset,List.mem_map]

def Requests (Q : q.TimedContacts ι) (E : Sides) : Prop :=
  ∀ u v : Fin R.children.card, Identifies n E (R.childAt u) (R.childAt v) ↔
    ∃ i, Q.source i = u ∧ Q.target i = v

theorem Indexing.requests (h : Indexing R U σ) (he : Requests Q E) (e : Index) :
    e ∈ localPairs n U E ↔ ∃ i, indexOf σ Q i = e := by
  rw [localPairs,List.mem_filter,indices_iff,h.size,localLink_iff]
  constructor
  · rintro ⟨⟨hl,hr⟩,hit⟩
    let i : Fin R.children.card := ⟨e.1,hl⟩
    let j : Fin R.children.card := ⟨e.2,hr⟩
    have hmem : Identifies n E (R.childAt (σ i)) (R.childAt (σ j)) := by
      rw [← h.labels,← h.labels]
      exact hit
    obtain ⟨t,hs,ht⟩ := (he _ _).mp hmem
    refine ⟨t,?_⟩
    rw [indexOf,hs,ht,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  · rintro ⟨t,rfl⟩
    refine ⟨⟨(σ.symm (Q.source t)).isLt,(σ.symm (Q.target t)).isLt⟩,?_⟩
    dsimp only [indexOf]
    simp only [h.labels,Equiv.apply_symm_apply]
    exact (he _ _).mpr ⟨t,rfl,rfl⟩

theorem Indexing.describes (h : Indexing R U σ) (he : Requests Q E)
    (hs : s ∈ q.steps) (ha : DeleteFor s a) :
    Describes σ Q s (logEntry n U (localPairs n U E) a) := by
  refine ⟨h.members ha.rest,h.members ha.ends,?_⟩
  intro e
  dsimp only [logEntry]
  rw [List.mem_filter,h.requests he,List.contains_iff_mem]
  constructor
  · rintro ⟨⟨i,rfl⟩,hm⟩
    have hv := (h.members ha.ends (σ.symm (Q.source i))).mp hm
    rw [Equiv.apply_symm_apply] at hv
    refine ⟨i,?_,rfl⟩
    by_contra hn
    exact disjoint_left.mp (q.disjoint (Q.scheduled i) hs hn) (Q.starts i) hv
  · rintro ⟨i,hi,rfl⟩
    refine ⟨⟨i,rfl⟩,(h.members ha.ends (σ.symm (Q.source i))).mpr ?_⟩
    rw [Equiv.apply_symm_apply,← hi]
    exact Q.starts i

end
end Reservations.Paper.Attach
#print axioms Reservations.Paper.Attach.Indexing.describes
