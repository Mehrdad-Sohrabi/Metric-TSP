import CloudCoverHeadList
import Deterministic.Costs
import Reservations.ChainHeads
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Free virtual edges are the two orientations of each zero-price
edge in the supplied minimum tree. Names are the singleton atoms, so no
head selection is needed on these columns. -/
namespace Reservations.Paper.DirectedLP
open Finset Classical MetricTSP TSPGap Flex SmallCut Laminar Grid RecursiveTSP Bands

def matrixAt (p : MatrixInput) (e : ℕ × ℕ) := p.2.getD (e.1*p.1 + e.2) 0

def orientations (e : ℕ × ℕ) : Sides := [([e.1],[e.2]),([e.2],[e.1])]

def freeEdges (p : MatrixInput) (es : Edges) : Sides :=
  (es.filter fun e => matrixAt p e == 0).flatMap orientations

set_option maxHeartbeats 1600000
set_option maxRecDepth 8500

private theorem row_index {α β : Type} (A : List α) (B : List β) (f : α → β → ℚ)
    {i j : ℕ} (hi : i < A.length) (hj : j < B.length) :
    (A.flatMap fun a => B.map (f a)).getD (i*B.length+j) 0 = f A[i] B[j] := by
  induction A generalizing i with
  | nil => simp at hi
  | cons a A ih =>
    rw [List.flatMap_cons]
    cases i with
    | zero =>
      simp only [zero_mul,zero_add,List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by simpa using hj : j < (B.map (f a)).length),
        List.getElem?_map,List.getElem?_eq_getElem hj,Option.map_some,Option.getD_some,
        List.getElem_cons_zero]
    | succ i =>
      rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by
          rw [List.length_map,Nat.succ_mul];omega),
        List.length_map,Nat.succ_mul,show i*B.length+B.length+j-B.length = i*B.length+j by omega,
        ←List.getD_eq_getElem?_getD]
      exact ih (by simpa using hi)

variable {n : ℕ} {c : Prices n} {es : Edges} {T : Finset (Label n)}

theorem matrixAt_spec (c : Prices n) (i j : Fin n) :
    matrixAt (input c) (i.val,j.val) = c s(i,j) := by
  simpa [matrixAt,input,table] using row_index (List.finRange n) (List.finRange n)
    (fun a b => c s(a,b)) (show i.val < (List.finRange n).length by simpa using i.isLt)
      (show j.val < (List.finRange n).length by simpa using j.isLt)

theorem edge_names (h : Represents es T.val) (e : ℕ × ℕ) :
    (∃ p ∈ es, s(p.1,p.2) = s(e.1,e.2)) ↔
      ∃ i j : Fin n, s(i,j) ∈ T ∧ (i.val,j.val) = e := by
  have hm := congrArg (fun M : Multiset (Sym2 ℕ) => s(e.1,e.2) ∈ M) h
  change (s(e.1,e.2) ∈ ((es.map (fun e => s(e.1,e.2)) : List _) : Multiset _)) =
    (s(e.1,e.2) ∈ T.val.map (Sym2.map Fin.val)) at hm
  rw [Multiset.mem_coe,List.mem_map,Multiset.mem_map] at hm
  rw [iff_of_eq hm]
  constructor
  · rintro ⟨w,hw,hwe⟩
    induction w using Sym2.ind with
    | _ i j =>
      change s(i.val,j.val) = s(e.1,e.2) at hwe
      rcases Sym2.eq_iff.mp hwe with hz|hz
      · exact ⟨i,j,hw,Prod.ext hz.1 hz.2⟩
      exact ⟨j,i,by rwa [Sym2.eq_swap],Prod.ext hz.2 hz.1⟩
  · rintro ⟨i,j,hij,rfl⟩
    exact ⟨_,hij,rfl⟩

theorem freeEdges_spec (h : Represents es T.val) (U V : Finset (Fin n)) :
    (∃ e ∈ freeEdges (input c) es, members n e.1 = U ∧ members n e.2 = V) ↔
      ∃ i j : Fin n, s(i,j) ∈ zeroEdges (realCost c) T ∧ {i} = U ∧ {j} = V := by
  have singleton (i : Fin n) : members n [i.val] = {i} := by
    ext j
    simp [mem_members,Fin.ext_iff]
  have zero (i j : Fin n) : matrixAt (input c) (i.val,j.val) = 0 ↔ realCost c s(i,j) = 0 := by
    simp [matrixAt_spec,realCost]
  constructor
  · rintro ⟨e,he,rfl,rfl⟩
    obtain ⟨p,hp,he⟩ := List.mem_flatMap.mp he
    obtain ⟨hm,hz⟩ := List.mem_filter.mp hp
    obtain ⟨i,j,hij,rfl⟩ := (edge_names h p).mp ⟨p,hm,rfl⟩
    have hit : s(i,j) ∈ zeroEdges (realCost c) T :=
      mem_filter.mpr ⟨hij,(zero i j).mp (beq_iff_eq.mp hz)⟩
    simp only [orientations,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl
    · exact ⟨i,j,hit,(singleton _).symm,(singleton _).symm⟩
    exact ⟨j,i,by rwa [Sym2.eq_swap],(singleton _).symm,(singleton _).symm⟩
  · rintro ⟨i,j,hij,rfl,rfl⟩
    obtain ⟨hm,hz⟩ := mem_filter.mp hij
    obtain ⟨⟨a,b⟩,he,hp⟩ := (edge_names h (i.val,j.val)).mpr ⟨i,j,hm,rfl⟩
    refine ⟨([i.val],[j.val]),List.mem_flatMap.mpr ?_,singleton _,singleton _⟩
    change s(a,b) = s(i.val,j.val) at hp
    rcases Sym2.eq_iff.mp hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨_,List.mem_filter.mpr ⟨he,beq_iff_eq.mpr ((zero i j).mpr hz)⟩,by simp [orientations]⟩
    · exact ⟨_,List.mem_filter.mpr ⟨he,beq_iff_eq.mpr ((zero j i).mpr (by rwa [Sym2.eq_swap]))⟩,
        by simp [orientations]⟩

end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.freeEdges_spec
