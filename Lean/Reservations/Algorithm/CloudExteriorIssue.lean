import CloudExteriorBid
import CloudExteriorRanked
import CloudExteriorIdentify
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! For a chosen color, remove its reserved labels and issue the
corresponding shore and allowed-edge tests to the parity machine. -/
namespace Reservations.Exterior.Code
open Finset TSPGap RecursiveTSP.Pricing Trees Exchange Paper.Flex Paper.SmallCut
  Paper.Cable Proposals Paint
open MetricTSP (edgePairs)
open scoped Classical
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

def permit (z : Bid) (e : Pair) :=
  outward z.2.2.1 z.2.2.1 e &&
    !(outward z.2.1 z.2.2.1 e &&
      !bridge z.2.2.1 (Paper.Proposals.common z.2.2.2.1 z.2.2.2.2) e)

def issue (n : ℕ) (z : Bid) : Source := (z.1,z.2.2.1,(edgePairs n).filter (permit z))

def stay (W : List Bid) (e : Pair) := !((W.map Prod.fst).contains e)

def job (n : ℕ) (L : List Pair) (W : List Bid) : Rows × List Source :=
  (L.filter (stay W),W.map (issue n))

variable {n : ℕ} {z : Bid} {e : Label n} {P U I C : Shore n}

theorem permit_iff (h : Interprets z e P U I C) :
    Renders (permit z) (cutEdges U \ forbidden P I C U) := by
  intro a
  simp only [permit,Bool.and_eq_true,Bool.not_eq_true',←Bool.not_eq_true,forbidden,mem_sdiff]
  rw [cut_renders n,outward_renders n,bridge_renders n,Paper.Proposals.common_eq,
    h.region,h.selected,h.inner,h.cap]

theorem render_marks {D : Finset (Label n)} {test : Pair → Bool}
    (h : Renders test D) (loop : ∀ e ∈ D, ¬e.IsDiag) :
    Marks D ((edgePairs n).filter test) := by
  intro u v
  simp only [List.mem_filter,MetricTSP.mem_edgePairs]
  constructor
  · rintro (⟨⟨lt,_⟩,ok⟩|⟨⟨lt,_⟩,ok⟩)
    · apply (h _).mp
      rw [code_mk,min_eq_left lt.le,max_eq_right lt.le]
      exact ok
    apply (h _).mp
    rw [code_mk,min_eq_right lt.le,max_eq_left lt.le]
    exact ok
  intro he
  have ok := (h _).mpr he
  have ne : u.val ≠ v.val := fun h => loop _ he (by simp [Fin.ext h])
  rcases lt_or_gt_of_ne ne with lt|lt
  · rw [code_mk,min_eq_left lt.le,max_eq_right lt.le] at ok
    exact .inl ⟨⟨lt,v.isLt⟩,ok⟩
  rw [code_mk,min_eq_right lt.le,max_eq_left lt.le] at ok
  exact .inr ⟨⟨lt,u.isLt⟩,ok⟩

theorem issue_ok (h : Interprets z e P U I C) :
    Names e (issue n z).1 ∧ Side U (issue n z).2.1 ∧
      Marks (cutEdges U \ forbidden P I C U) (issue n z).2.2 := by
  refine ⟨?_,?_,render_marks (permit_iff h) ?_⟩
  · exact h.edge.symm ▸ names_code e
  · intro i
    rw [← h.selected,mem_members]
    rfl
  intro a ha
  exact (mem_filter.mp (cutEdges_subset_edgeFinset'' U (mem_sdiff.mp ha).1)).2

section
variable {ι : Type} [DecidableEq ι] {D : Finset ι} {W : List Bid} {L : List Pair}
    {P U I C : ι → Shore n} {p : ι → Label n} {f : ι → Bid}
    {G F : Edges n} {x : Vec n} {r : Fin n}
    (rows : Lists D f W) (ok : ∀ i ∈ D, Interprets (f i) (p i) (P i) (U i) (I i) (C i))

include rows ok

theorem tests :
    Instructions D p U (allowed U fun i => forbidden (P i) (I i) (C i) (U i)) (W.map (issue n)) := by
  obtain ⟨z,nd,eq,rfl⟩ := rows
  exact ⟨z,issue n ∘ f,nd,eq,List.map_map,fun i hi => issue_ok (ok i hi)⟩

theorem stay_iff (a : Label n) :
    stay W (code a) = true ↔ ∀ i ∈ D, a ≠ p i := by
  obtain ⟨z,nd,rfl,rfl⟩ := rows
  simp only [stay,Bool.not_eq_true',←Bool.not_eq_true,List.contains_iff_mem,List.map_map,
    List.mem_map,List.mem_toFinset,Function.comp_apply,not_exists,not_and]
  exact forall_congr' fun i => forall_congr' fun hi => by
    rw [(ok i (List.mem_toFinset.mpr hi)).edge,(code_injective n).eq_iff,ne_comm]

theorem remaining (h : Joint x r F D P U I C p)
    (data : Ordered (F + copies D p) L) : Copies F (L.filter (stay W)) := by
  obtain ⟨z,eq,rfl⟩ := data
  rw [List.filter_map]
  apply Ordered.copies
  refine ⟨z.filter (stay W ∘ code),?_,rfl⟩
  change Multiset.filter (fun a => stay W (code a) = true) (z : Multiset (Label n)) = F
  rw [eq,Multiset.filter_add,Multiset.filter_eq_self.mpr,Multiset.filter_eq_nil.mpr,add_zero]
  · intro e he
    obtain ⟨i,hi,rfl⟩ := mem_copies.mp he
    exact fun keep => (stay_iff rows ok _).mp keep i hi rfl
  intro e he
  exact (stay_iff rows ok _).mpr fun i hi eq =>
    h.clear i hi e he (eq.symm ▸ h.links i hi)

end
end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.remaining
#print axioms Reservations.Exterior.Code.tests
